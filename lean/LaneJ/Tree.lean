import LaneJ.Node
import LaneJ.Stops
import LaneJ.Trail

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 1400000
variable {k r j p q h : ℕ} {a : Axes S} {P Q : Alg d}
variable {C : ℝ} {F : Alg d} {T : ℕ → Trial d}


structure Twig (d : Sites S) (a : Axes S) (h k : ℕ) where
  R : ℕ
  word : Alg d
  hist : Trail d a k (54*h) word R

def parent (F : Alg d) (x : Twig d a h k) :=
  (F*x.word)*(F*x.word)ᴴ

def relTrial (F : Alg d) (T : ℕ → Trial d) (x : Twig d a h k) :=
  (F*x.word)⁻¹ * branch h x.R (T x.R) x.word

def opened (a : Axes S) (r k : ℕ) (i : ℕ) := allowed a r (k+i)

theorem congruence (K X : Op ι) : K*(X*Xᴴ)*Kᴴ = (K*X)*(K*X)ᴴ := by
  simp only [conjTranspose_mul,mul_assoc]

theorem parent_pos (F : Alg d) (x : Twig d a h k) : 0 ≤ parent F x :=
  (posSemidef_self_mul_conjTranspose _).nonneg

theorem pool_closed (a : Axes S) (h k : ℕ) (T : ℕ → Trial d) (b : Bool) :
    ClosedClass (Pool a h k T b) :=
  ⟨Pool.empty,Pool.plus,Pool.scale⟩

theorem moment_pass {m : ℕ} {u c b : ℝ} {Y : ℕ → Alg d} (K : Alg d)
    (h : moment u k m (payFail c m Y) ≤ b • (1 : Alg d)) :
    ∑ i ∈ Finset.range (m+1),
      exp (u*(stride k i:ℝ)) • ((c*prob m i) • ((K*Y i)*(K*Y i)ᴴ)) ≤ b • (K*Kᴴ) := by
  have hh := amp_mono K h
  simp only [moment,payFail,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,
    mul_one,congruence] at hh
  exact hh

theorem moment_one {m : ℕ} {u c : ℝ} {Y : ℕ → Alg d} (K : Alg d)
    (h : moment u k m (payFail c m Y) ≤ 1) :
    ∑ i ∈ Finset.range (m+1),
      exp (u*(stride k i:ℝ)) • ((c*prob m i) • ((K*Y i)*(K*Y i)ᴴ)) ≤ K*Kᴴ := by
  simpa only [one_smul] using moment_pass (u := u) (k := k) (m := m) (b := 1)
    (c := c) (Y := Y) K (by rwa [one_smul])

theorem trial_fork (hF : IsUnit F) (hk : 16 ≤ k) (hc : 0 ≤ C)
    (x : Twig d a h k) (hr : x.R ≤ 66*h)
    (hx : TrialReady (opened a x.R k) (relTrial F T x) C k (x.R ≤ 60*h)) :
    Nonempty (Fork (parent F) Twig.R (Pool a h k T false) (Pool a h k T true)
      h (slowRate C k) fastRate (exp k) x) := by
  obtain ⟨m,Y,hy⟩ := split_at hx hc hk
  let child (i : ℕ) : Twig d a h k :=
    ⟨x.R+stride k i,x.word * Y i,trail_append x.hist (show k ≤ k+i by omega)
      (hy.letters i).supp (hy.letters i).unit (hy.letters i).size (hy.letters i).invSize⟩
  let K := F*x.word
  let Z := branch h x.R (T x.R) x.word
  let m₀ := fee k (x.R ≤ 60*h)
  let α := earlyWin C k (x.R ≤ 60*h)
  have hz : K * relTrial F T x = Z := by
    rw [relTrial,← mul_assoc,inv_right (hF.mul (trail_unit x.hist)),one_mul]
  have het (i) : parent F (child i) = (K*Y i)*(K*Y i)ᴴ := by
    simp only [parent,child,K,mul_assoc]
  have hw : 0 ≤ α := win_nonneg ..
  refine ⟨⟨m,child,fun i => m₀*prob m i,stride k,α • (Z*Zᴴ),
    pos_m hw (posSemidef_self_mul_conjTranspose _).nonneg,
    fun he => Pool.scale hw (Pool.win x.hist hr (by simp [he])),
    fun he => Pool.scale hw (Pool.win x.hist hr (by simp [he])),
    fun _ => mul_nonneg (fee_pos ..).le (prob_pos ..).le,fun i => by unfold stride; omega,
    fun i => rfl,?_,?_,?_,?_⟩⟩
  · have he := congrArg (fun A => K * A * Kᴴ) hy.total
    simp only [mul_add,add_mul,Finset.sum_mul,Finset.mul_sum,payFail,mul_smul_comm,smul_mul_assoc,
      congruence,hz,mul_one] at he
    simp only [het]
    exact he
  · intro hs; simp only [het]; exact moment_one K (hy.slow hs)
  · intro hs; simp only [het]; exact moment_pass K (hy.cross hs)
  · intro hs; simp only [het]; exact moment_one K (hy.fast (not_le.mpr hs))

def viable (C : ℝ) (h k : ℕ) :=
  16 ≤ k ∧ 0 < h ∧ gate (slowRate C k) h (54*h) ≤ exp (-√h) ∧
    discard fastRate (exp k) (67*h) h (54*h) ≤ 67*exp (-(1/8000)*(h:ℝ))

theorem viable_late (C : ℝ) : ∀ᶠ h : ℕ in atTop, viable C h (collar h) := by
  have ht := collar_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 16),eventually_gt_atTop 0,
    gate_small C,discard_small] with h hk hh hg hf
  exact ⟨hk,hh,hg,hf⟩

theorem run_tree (hF : IsUnit F) (hv : viable C h k) (hc : 0 ≤ C)
    (ready : ∀ x : Twig d a h k, x.R ≤ 66*h →
      TrialReady (opened a x.R k) (relTrial F T x) C k (x.R ≤ 60*h)) :
    ∃ E L R, Totals a h k F T (67*exp (-(1/8000)*(h:ℝ))) E L R := by
  let t : Twig d a h k := ⟨54*h,1,Trail.nil _⟩
  have h0 : parent F t = F*Fᴴ := by simp only [parent,t,mul_one]
  have ht : t.R = 54*h := rfl
  have hs : 66*h < t.R + 67*h := by have := hv.2.1; omega
  obtain ⟨E,L,R,he⟩ := stopped_tree (pool_closed a h k T false) (pool_closed a h k T true)
    (slow_pos C k) (show 0 ≤ fastRate by unfold fastRate; norm_num) (exp_pos k).le
    (parent_pos F) (fun x hx => trial_fork hF hv.1 hc x hx (ready x hx)) t hs
  refine ⟨E,L,R,he.early,he.late,⟨Matrix.nonneg_iff_posSemidef.mp he.ep,
    Matrix.nonneg_iff_posSemidef.mp he.lp,Matrix.nonneg_iff_posSemidef.mp he.fp⟩,
    he.total.trans h0,psd_iff.mpr ?_,psd_iff.mpr ?_⟩
  · rw [← h0]
    exact he.slow.trans (scale_m hv.2.2.1 (parent_pos _ _))
  · rw [← h0]
    exact he.loss.trans (scale_m hv.2.2.2 (parent_pos _ _))

end TwoD.J
