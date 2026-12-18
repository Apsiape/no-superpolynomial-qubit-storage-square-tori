import LaneB.CoastRestore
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
theorem CoastParams.short_speed {t : ℝ} (ht : |t| ≤ b.time k) :
    b.velocity * |t| - b.rate*k ≤ -(b.rate-1)*k := by
  have h₁ := (le_div_iff₀ b.delay_pos).mp ht
  have h₂ : b.velocity ≤ b.delay := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg t)]

theorem rim_evolve (hf : b.valid F) {X : Alg e} (hx : Supported e p.band X)
    (hm : ‖X‖ ≤ b.mass*k) {t : ℝ} (ht : |t| ≤ b.time k) :
    ‖evolve (energy F) X t - truncate p.band k (evolve (energy F) X t)‖ ≤ b.tail k := by
  rw [← turn_evolve (energy_hermitian F)]
  have hc := b.coeff_nn
  have hn := b.mass_nn
  have hl : 2*(b.dim:ℝ)^2 ≤ b.coeff :=
    le_add_of_nonneg_left (add_nonneg (b.factor_nn _) (b.factor_nn _))
  apply (locality_turn b.rate_nn hf hx k t).trans
  unfold CoastParams.tail
  exact mul_le_mul (mul_le_mul (mul_le_mul hl (Nat.cast_le.mpr p.area) (by positivity) hc)
    hm (norm_nonneg _) (by positivity)) (Real.exp_le_exp.mpr (CoastParams.short_speed ht))
    (Real.exp_pos _).le (by positivity)

def rimMotion (u : Finset (Torus L)) (k : ℕ) (A X : Alg e) (t : ℝ) :=
  Complex.I • truncate u k (evolve A X (-t))

theorem rim_motion_cont (u : Finset (Torus L)) (k : ℕ) (A X : Alg e) :
    Continuous (rimMotion u k A X) := by
  have hc : Continuous (evolve A X) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt
  exact ((projectOnto e (ballOn u k)).continuous.comp (hc.comp continuous_id.neg)).const_smul Complex.I

theorem rim_motion_unit (u : Finset (Torus L)) (k : ℕ) {A X : Alg e}
    (ha : A.IsHermitian) (hx : X.IsHermitian) (t : ℝ) :
    leftFlow (rimMotion u k A X) t ∈ unitary (Alg e) := by
  apply left_unitary (rim_motion_cont _ _ _ _)
  intro v
  simp only [rimMotion,conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,
    truncate,avg_adj,evolve_herm ha hx]

theorem rim_motion_support (p : CoastLine s m n k) (A X : Alg e) (t : ℝ) :
    Supported e p.belt (leftFlow (rimMotion p.band k A X) t) := by
  apply left_supported (rim_motion_cont _ _ _ _)
  intro v
  have hh := supported_mono (expand_rim s p.level k)
    (trunc_supported p.band k (evolve A X (-v)))
  exact support_iff_miss.mpr fun x hx i j =>
    (support_iff_miss.mp hh x hx i j).smul_left Complex.I

def CoastParams.localError (b : CoastParams) (k : ℕ) := Real.exp 1*b.tail k

theorem CoastParams.local_pays (k : ℕ) :
    b.localError k ≤ b.err k ∧ ((b.weight k)^4+1)*b.localError k ≤ b.err k := by
  have h := b.pays k
  exact ⟨mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (b.tail_nn k) one_le_two).trans h.1)
    (Real.exp_pos _).le,h.2.2⟩

theorem rim_echo (hf : b.valid F) (hs : s.Nonempty) (hk : ⌈b.range⌉₊ ≤ k)
    (p : CoastLine s b.span ⌈b.range⌉₊ k) (hb : b.load k*b.time k ≤ 1)
    {t : ℝ} (ht : |t| ≤ b.time k) :
    ∃ U ∈ unitary (Alg e), Supported e p.belt U ∧
      ‖echo (energy F) (energy (parted F p.inside)) t - U‖ ≤ b.localError k * |t| := by
  let X := energy (parted F p.inside)-energy F
  have hh : X = -excision F p.inside := (neg_sub _ _).symm
  have he := excised_terms hf hs hk p
  have hx : Supported e p.band X := by
    rw [hh]; exact support_iff_miss.mpr fun x h i j => (support_iff_miss.mp he.supp x h i j).neg_left
  have hm : ‖X‖ ≤ b.mass*k := by rw [hh,norm_neg]; exact he.size
  have ha := energy_hermitian F
  have hu := rim_motion_unit p.band k ha (show X.IsHermitian from (energy_hermitian _).sub ha)
  refine ⟨_,hu t,rim_motion_support p _ _ _,?_⟩
  have hv (u) (h : u ∈ Set.uIcc (0:ℝ) t) :
      ‖echoGen (energy F) (energy (parted F p.inside)) u - rimMotion p.band k (energy F) X u‖ ≤
      b.tail k := by
    rw [echoGen,rimMotion,← smul_sub,norm_smul,Complex.norm_I,one_mul]
    exact rim_evolve hf hx hm (by rw [abs_neg]; exact (abs_uIcc h).trans ht)
  rw [echo_flow,CoastParams.localError,mul_assoc]
  apply (unitary_compare (rim_motion_cont _ _ _ _) (echo_cont _ _) (b.tail_nn _) hu hv).1.trans
  have h₀ := b.tail_nn k
  apply exp_small (by positivity)
  exact (mul_le_mul ((le_mul_of_one_le_left h₀ one_le_two).trans (b.pays k).1)
    ht (abs_nonneg t) (b.load_nn k)).trans hb

end TwoD.B

