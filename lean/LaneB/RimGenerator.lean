import LaneB.SplitFlow
import LaneB.CoastSplit
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : CoastLine s b.span ⌈b.range⌉₊ k}
def clippedGen (p : CoastLine s m n k) (K V X : Alg e) (y t : ℝ) :=
  truncate p.band k (cutIntegral y (K + t • V) X)

theorem clipped_cont {K V : Alg e} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (p : CoastLine s m n k) (X : Alg e) {y : ℝ} (hy : |y| ≤ 1/2) :
    Continuous (clippedGen p K V X y) :=
  (projectOnto e (ballOn p.band k)).continuous.comp
    (cut_integral_cont (by fun_prop) (segment_herm hk hv) X hy)

theorem clipped_support (p : CoastLine s m n k) (K V X : Alg e) (y t : ℝ) :
    Supported e p.belt (clippedGen p K V X y t) :=
  supported_mono (expand_rim _ _ _) (trunc_supported _ _ _)

theorem clipped_skew {K V X : Alg e} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (hx : X.IsHermitian) (p : CoastLine s m n k) (t : ℝ) :
    (clippedGen p K V X 0 t)ᴴ = -clippedGen p K V X 0 t := by
  rw [clippedGen,truncate,avg_adj,← generator_A (segment_herm hk hv t),cut_skew
    (segment_herm hk hv t) hx,avg_neg]

theorem clipped_norm {K V X : Alg e} (hk : K.IsHermitian) (hv : V.IsHermitian)
    (hx : ‖X‖ ≤ b.mass*k) (p : CoastLine s m n k) (t : ℝ) :
    ‖-clippedGen p K V X (1/2) t‖ ≤ b.loss*k := by
  rw [norm_neg]
  apply (avg_norm _ _).trans
  apply (cut_norm (segment_herm hk hv _) (by norm_num : |(1:ℝ)/2| ≤ 1/2) _).trans
  exact (mul_le_mul_of_nonneg_right hx (kernelCost_nn _ _)).trans_eq (mul_right_comm _ _ _)

theorem clipped_error {K V X : Alg e} (hp : Supported e p.band X) (hx : ‖X‖ ≤ b.mass*k)
    {t y : ℝ} (hy : y = 0 ∨ y = 1/2) (hf : b.valid F) (he : K + t • V = energy F) :
    ‖cutIntegral y (K + t • V) X - clippedGen p K V X y t‖ ≤ b.tail k := by
  have hy' : |y| ≤ 1/2 := by rcases hy with rfl|rfl <;> norm_num
  have hl : b.factor y ≤ b.coeff := by
    unfold CoastParams.coeff
    rcases hy with rfl|rfl <;> linarith [b.factor_nn 0,b.factor_nn (1/2),sq_nonneg (b.dim:ℝ)]
  rw [clippedGen,he]
  apply (cut_tail b.rate_nn hy' hf hp k).trans
  have hc := b.coeff_nn
  have hn := b.mass_nn
  unfold CoastParams.tail
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul (mul_le_mul hl (Nat.cast_le.mpr p.area) (by positivity) hc) hx
      (norm_nonneg _) (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem cut_additive {K : Op ι} (hk : K.IsHermitian) (X Y : Op ι) {y : ℝ} (hy : |y| ≤ 1/2) :
    cutIntegral y K (X+Y) = cutIntegral y K X + cutIntegral y K Y := by
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using
    cut_sum hk (fun a : Bool => if a then X else Y) hy

structure RimTerms (p : CoastLine s b.span ⌈b.range⌉₊ k) (X : Alg e) : Prop where
  herm : X.IsHermitian
  supp : Supported e p.band X
  size : ‖X‖ ≤ b.mass*k

theorem excised_terms (hf : b.valid F) (hs : s.Nonempty) (hk : ⌈b.range⌉₊ ≤ k)
    (p : CoastLine s b.span ⌈b.range⌉₊ k) : RimTerms (b := b) p (excision F p.inside) :=
  ⟨excision_herm _ _,(cut_coast hf hs hk p).1,(cut_coast hf hs hk p).2⟩

theorem clipped_sum {u v : CoastLine s b.span ⌈b.range⌉₊ k} {K X Y : Alg e}
    (hx : RimTerms (b := b) u X) (hy : RimTerms (b := b) v Y) {t y : ℝ}
    (hc : y = 0 ∨ y = 1/2) (hf : b.valid F) (he : K + t • (X+Y) = energy F) :
    ‖cutIntegral y (K+t • (X+Y)) (X+Y) -
      (clippedGen u K (X+Y) X y t + clippedGen v K (X+Y) Y y t)‖ ≤ 2*b.tail k := by
  have hh : (K + t • (X+Y)).IsHermitian := he.symm ▸ energy_hermitian _
  have hh' : |y| ≤ 1/2 := by rcases hc with rfl|rfl <;> norm_num
  rw [cut_additive hh X Y hh',add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (clipped_error hx.supp hx.size hc hf he)
    (clipped_error hy.supp hy.size hc hf he))

end TwoD.B

