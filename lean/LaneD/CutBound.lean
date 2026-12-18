import LaneD.Cuts
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {I : Finset (Fin h.count)}

variable {s : ℝ} {a c : Fin h.count → Bool}

def cutMass (b : Bounds) (n : ℕ) := (n:ℝ)*(2*b.J₀)

theorem cutMass_nn (b : Bounds) (n : ℕ) : 0 ≤ cutMass b n :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (zero_le_one.trans b.hJ))

theorem kick_packet (hb : Bounded b β h) {w v : Fin h.count → ℝ}
    (hw : ∀ i, |w i| ≤ 1) (hf : Few h I v) (hs : s ≤ s₀ b) {u : ℝ} (hu : u ∈ Icc 0 s) :
    ‖kick (packet β h w) u (packet β h v)‖ ≤ cutMass b I.card := by
  rw [packet_eq β h w,packet_few hf,kick,Matrix.mul_sum,Matrix.sum_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ I, 2*b.J₀)
  · apply Finset.sum_le_sum
    intro i _
    apply (short_supported b (varied h w) β (varied_bound hb hw) (h.supp i) (hb.2 i).1
      _ (supported_scale (supported_scale (h.localTerm i) β) (v i)) u
      (by rw [abs_of_nonneg hu.1];exact hu.2.trans hs)).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) (hf.1 i)).trans (hb.2 i).2) (by norm_num)
  · rw [Finset.sum_const,nsmul_eq_mul];exact le_rfl

theorem mix_bound (a c : Fin h.count → Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ i, |mixAt (a i) (c i) t| ≤ 1 := fun _ =>
  (abs_of_nonneg (mix_mem _ _ ht).1).le.trans (mix_mem _ _ ht).2

theorem cut_corridor (hb : Bounded b β h) (hc : CutSet h I a c) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) :
    Corridor (β • energy h) (cutBase β h a) (restored β h a c) s (cutMass b I.card) := by
  have hk (w : Fin h.count → Bool) : (cutBase β h w).IsHermitian :=
    scaled_herm (energy_hermitian _) _
  refine ⟨scaled_herm (energy_hermitian _) _,hk a,(hk c).sub (hk a),hs,cutMass_nn _ _,
    ?_,?_,?_⟩
  · intro t ht u hu
    rw [mix_packet,restored,cut_packet,cut_packet,packet_sub]
    exact kick_packet hb (mix_bound a c ht) (cut_few hc) hs' hu
  · intro t ht u hu
    rw [mix_packet,← packet_one,packet_sub]
    exact kick_packet hb (fun i => by simp) (reverse_few (mix_few hc ht)) hs' hu
  · intro t ht u hu
    rw [mix_packet,← packet_one,packet_sub]
    exact kick_packet hb (mix_bound a c ht) (mix_few hc ht) hs' hu

theorem evolve_turn {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (β t : ℝ) :
    evolve (β • H) X t = turn H (β*t) X := by
  rw [← evolve_change,evolve_move,turn_eq hh,mul_comm Complex.I]

open Real
variable {F : Tests d} {z : ℂ} {Q : Op (Config d × κ)} {M : ℝ}

theorem track_var (hb : Bounded b β h) (hz : |z.re| ≤ s₀ b)
    (hm : 0 ≤ M) (he : UniformTrack z β (energy h) Q F M)
    {v : Fin h.count → ℝ} (hf : Few h I v) (u : ℝ) :
    ∀ i : Fin h.count, Tracked z (β • energy h) Q
      (turn (energy h) (β*u) (v i • (β • h.term i)))
      (termCost b * sizeAt β M (β*u)) := by
  have ha (i : Fin h.count) := track_term hb hz
    (show 0 ≤ sizeAt β M (β*u) from mul_nonneg hm (exp_pos _).le) (he (β*u)) i
  intro i
  rw [← Complex.coe_smul (v i) (β • h.term i),turn_eq (energy_hermitian h),move_scale,
    ← turn_eq (energy_hermitian h)]
  apply track_mono (track_scale (ha i) (v i:ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (mul_nonneg (termCost_nn _) (mul_nonneg hm (exp_pos _).le)) (hf.1 i)

theorem track_packet (hb : Bounded b β h) (hβ : 0 < β) (hz : |z.re| ≤ s₀ b)
    (hm : 0 ≤ M) (he : UniformTrack z β (energy h) Q F M)
    {v : Fin h.count → ℝ} (hf : Few h I v) (u : ℝ) :
    Tracked z (β • energy h) Q (evolve (β • energy h) (packet β h v) u)
      (I.card * termCost b * M * exp ((2*π)*|u|)) := by
  have ht : rateExp β * |β*u| = 2*π*|u| := by
    rw [abs_mul,abs_of_pos hβ,rateExp];field_simp
  rw [evolve_turn (energy_hermitian h) (packet β h v) β u,packet_few (β:=β) hf]
  have hu := track_var hb hz hm he hf u
  have hturn (f : Fin h.count → Alg d) :
      turn (energy h) (β*u) (∑ i ∈ I, f i) = ∑ i ∈ I, turn (energy h) (β*u) (f i) := by
    simp only [turn_eq (energy_hermitian h),move,Matrix.mul_sum,Matrix.sum_mul]
  rw [hturn (fun i => v i • (β • h.term i))]
  have hh := track_sum (K := β • energy h) (z := z) (Q := Q) I (fun i => turn (energy h) (β*u) (v i • (β • h.term i))) (fun _ => termCost b * sizeAt β M (β*u)) (fun i _ => hu i)
  rw [Finset.sum_const,nsmul_eq_mul,sizeAt,ht,
    show (I.card:ℝ) * (termCost b * (M*exp (2*π*|u|))) =
      I.card * termCost b * M * exp (2*π*|u|) by ring] at hh
  exact hh

end TwoD.D
