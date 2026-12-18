import LaneD.Powers
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open Complex.HadamardThreeLines

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {l u : ℝ}

/-- Entire with bounded norm on the indicated closed strip. -/
def OnStrip (l u : ℝ) (f : ℂ → E) : Prop :=
  Differentiable ℂ f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, l ≤ z.re → z.re ≤ u → ‖f z‖ ≤ C

theorem slab_bdd {f : ℂ → E} (h : OnStrip l u f) :
    BddAbove ((norm ∘ f) '' verticalClosedStrip l u) := by
  obtain ⟨C,_,hc⟩ := h.2
  exact ⟨C,by rintro _ ⟨z,hz,rfl⟩;exact hc z hz.1 hz.2⟩

theorem slab_three {f : ℂ → E} (h : OnStrip l u f) (hlu : l < u)
    {a b : ℝ} (ha : ∀ z : ℂ, z.re = l → ‖f z‖ ≤ a)
    (hb : ∀ z : ℂ, z.re = u → ‖f z‖ ≤ b) {z : ℂ} (hz : z.re ∈ Icc l u) :
    ‖f z‖ ≤ a ^ (1 - (z.re-l)/(u-l)) * b ^ ((z.re-l)/(u-l)) :=
  norm_le_interp_of_mem_verticalClosedStrip' hlu hz h.1.diffContOnCl (slab_bdd h) ha hb

theorem slab_const (x : E) : OnStrip l u (fun _ => x) :=
  ⟨differentiable_const _,‖x‖,norm_nonneg _,fun _ _ _ => le_rfl⟩

theorem slab_map {f : ℂ → E} (T : E →L[ℂ] F) (h : OnStrip l u f) :
    OnStrip l u (fun z => T (f z)) := by
  obtain ⟨C,hc,hf⟩ := h.2
  exact ⟨T.differentiable.comp h.1,‖T‖ * C, by positivity,fun z ha hb =>
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf z ha hb) (norm_nonneg _))⟩

theorem slab_mul {R : Type} [NormedRing R] [NormedAlgebra ℂ R]
    {f g : ℂ → R} (hf : OnStrip l u f) (hg : OnStrip l u g) :
    OnStrip l u (fun z => f z * g z) := by
  obtain ⟨C,hc,hC⟩ := hf.2
  obtain ⟨D,hd,hD⟩ := hg.2
  exact ⟨hf.1.fun_mul hg.1,C*D,by positivity,fun z a b =>
    (norm_mul_le _ _).trans (mul_le_mul (hC z a b) (hD z a b) (norm_nonneg _) hc)⟩

theorem slab_sub {f g : ℂ → E} (hf : OnStrip l u f) (hg : OnStrip l u g) :
    OnStrip l u (fun z => f z - g z) := by
  obtain ⟨C,hc,hC⟩ := hf.2
  obtain ⟨D,hd,hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1,C+D,by positivity,fun z a b =>
    (norm_sub_le _ _).trans (add_le_add (hC z a b) (hD z a b))⟩

theorem slab_trace {f : ℂ → Op ι} (h : OnStrip l u f) :
    OnStrip l u (fun z => trace (f z)) := slab_map (trC ι) h

theorem slab_pow (X : Op ι) (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hf : Differentiable ℂ f) (hg : Continuous g) (he : ∀ z, (f z).re = g z.re) :
    OnStrip l u (fun z => powM X (f z)) := by
  have hc := (powM_diff X).continuous.comp (Complex.continuous_ofReal.comp hg)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc l u))
  refine ⟨(powM_diff X).comp hf,|C|,abs_nonneg _,fun z a b => ?_⟩
  rw [powM_norm,he]
  exact (hC z.re ⟨a,b⟩).trans (le_abs_self _)

theorem slab_ce (H : Op ι) (hh : H.IsHermitian) (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hf : Differentiable ℂ f) (hg : Continuous g) (he : ∀ z, (f z).re = g z.re) :
    OnStrip l u (fun z => ce H (f z)) := by
  have hs : IsSelfAdjoint H := hh
  simpa only [powM,CFC.log_exp H hs] using
    (slab_pow (l := l) (u := u) (NormedSpace.exp H) f g hf hg he)

end TwoD.D
