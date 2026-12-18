import LaneD.Weighted
import LaneA.Signal
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def errC (K : Op ι) (z : ℂ) (Q : Op ι) : SuperC ι :=
  LinearMap.toContinuousLinearMap {
    toFun := err K z Q
    map_add' := by
      intros
      simp only [err,add_mul,mul_add,move_sum]
      abel
    map_smul' := by intros; simp only [err,smul_mul_assoc,mul_smul_comm,move_scale,
        RingHom.id_apply,smul_sub] }

def liftedErr (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) : Op ι →L[ℂ] Op (ι × κ) :=
  (errC (liftR κ K) z Q).comp (liftC κ)

theorem liftedErr_eq (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) (X : Op ι) :
    liftedErr z K Q X = err (liftR κ K) z Q (liftR κ X) := rfl

def Tracked (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) (A : Op ι) (M : ℝ) : Prop :=
  Tested z (liftedErr z K Q A) M

def AllTracked (z : ℂ) (K H : Alg d) (Q : Op (Config d × κ)) (F : Tests d) (t M : ℝ) :=
  ∀ x a, Tracked z K Q (turn H t (letter F x a)) M

variable {z : ℂ} {K A B : Op ι} {Q : Op (ι × κ)} {M N : ℝ}

theorem track_mul [Nonempty ι] (hk : K.IsHermitian) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : Wing K z.re A p) (hb : Wing K z.re B q)
    (h1 : Tracked z K Q A M) (h2 : Tracked z K Q B N) :
    Tracked z K Q (A*B) (p*N+q*M) := by
  rw [Tracked,liftedErr_eq,lift_mul]
  rw [Tracked,liftedErr_eq] at h1 h2
  apply tested_prod h1 h2 hp hq ((lift_norm A).trans ha.1)
  rw [lift_move]
  exact (lift_norm _).trans ((move_norm hk z B).le.trans hb.2)

theorem track_one (z : ℂ) (K : Op ι) (Q : Op (ι × κ)) : Tracked z K Q 1 0 := by
  rw [Tracked,liftedErr_eq,B.lift_one,err,move_one,mul_one,one_mul,sub_self]
  exact tested_zero z

theorem track_mono (ha : Tracked z K Q A M) (hm : M ≤ N) : Tracked z K Q A N :=
  tested_mono ha hm

theorem track_sum {I : Type} (s : Finset I)
    (f : I → Op ι) (b : I → ℝ) (h : ∀ i ∈ s, Tracked z K Q (f i) (b i)) :
    Tracked z K Q (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  rw [Tracked,map_sum]
  exact tested_sum s (fun i => liftedErr z K Q (f i)) b h

theorem track_scale (h : Tracked z K Q A M) (c : ℂ) : Tracked z K Q (c • A) (‖c‖ * M) := by
  rw [Tracked,map_smul]
  exact tested_smul h c

theorem track_sub (h : Tracked z K Q A M) (g : Tracked z K Q B N) :
    Tracked z K Q (A-B) (M+N) := by
  rw [Tracked,map_sub]
  exact tested_sub h g

end TwoD.D
