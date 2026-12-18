import LaneD.CoastCost
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

def Confined (s : Finset S) (E : Channel (Config d) (Config d)) :=
  ∀ t, s ⊆ t → ∀ X, Supported d t X → Supported d t (adjAct E X)

def Fixes (α : ℝ) (ρ : Op (ι × κ)) (E : Channel ι ι) :=
  Within α (amplify E.act ρ) ρ

theorem uses_chain {E F C : Channel (Config d) (Config d)}
    (hc : ∀ X, adjAct C X = adjAct E (adjAct F X))
    {s : Finset S} (he : Uses s E) : Uses s C := by
  intro X
  rw [hc]
  exact he _

theorem confined_chain {E F C : Channel (Config d) (Config d)}
    (hc : ∀ X, adjAct C X = adjAct E (adjAct F X))
    {s : Finset S} (he : Confined s E) (hf : Confined s F) : Confined s C := by
  intro t ht X hx
  rw [hc]
  exact he t ht _ (hf t ht _ hx)

theorem fixes_chain {E F C : Channel ι ι} {ρ : Op (ι × κ)} {α δ : ℝ}
    (hc : ∀ X, C.act X = F.act (E.act X)) (he : Fixes α ρ E) (hf : Fixes δ ρ F) :
    Fixes (α+δ) ρ C := by
  have hm : C.act = F.act ∘ E.act := funext hc
  rw [Fixes,hm,← amplify_comp]
  exact within_add (wide_contract F he) hf

theorem confined_pull {I : Type} [Fintype I] {s : Finset S} {V : I → Alg d}
    (hv : ∀ i, Supported d s (V i)) {X : Alg d} (hx : Supported d s X) :
    Supported d s (pull V X) :=
  supported_sum _ fun i _ => sup_mul (sup_mul (sup_star (hv i)) hx) (hv i)

theorem defect_local {I : Type} [Fintype I] {s : Finset S} {V : I → Alg d}
    (hv : ∀ i, Supported d s (V i)) :
    Supported d s (CFC.sqrt (1-pull V 1)) := by
  have ho : Supported d s 1 := support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _
  exact sqrt_support (supported_sub ho (confined_pull hv ho))

def completeK {I : Type} [Fintype I] (V : I → Op ι) : Option I → Op ι
  | some i => V i
  | none => CFC.sqrt (1 - pull V 1)

theorem complete_tp {I : Type} [Fintype I] {V : I → Op ι} (hv : pull V 1 ≤ 1) :
    pull (completeK V) 1 = 1 := by
  have hd : 0 ≤ 1 - pull V 1 := sub_nonneg.mpr hv
  have he := sqrt_gram (1-pull V 1) hd
  rw [(CFC.sqrt_nonneg (1-pull V 1)).posSemidef.isHermitian.eq] at he
  rw [pull,Fintype.sum_option]
  simp only [completeK,mul_one,(CFC.sqrt_nonneg (1-pull V 1)).posSemidef.isHermitian.eq,
    he,← pull_one]
  abel

theorem complete_gains {I : Type} [Fintype I] (V : I → Op ι) {X : Op ι} (hx : 0 ≤ X) :
    pushState V X ≤ pushState (completeK V) X := by
  rw [pushState,pushState,Fintype.sum_option]
  simp only [completeK]
  exact le_add_of_nonneg_left (hx.posSemidef.mul_mul_conjTranspose_same _).nonneg

end TwoD.D
