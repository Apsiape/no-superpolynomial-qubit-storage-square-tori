import LaneJ.LocalLimit

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h k r : ℕ} {g : Mesh L n h} {d : Sites (Torus L)} {i : Torus n}
    {f : Frame d n} {b : Bool} {G₀ F P : Alg d} {A B H δ : ℝ}
    {T : Trial d} {m : Auxiliary d}
open Real
set_option maxHeartbeats 1800000

variable {c C θ : ℝ} {W : Alg d}

theorem islands_slow {m : ℕ} (hc : 0 ≤ C)
    (hi : Islands h m W f θ C c) : Islands h m W f θ C (min c (1/8000)) := by
  intro F X hx s hs
  obtain ⟨U,hu,hv,hw⟩ := hi F X hx s hs
  refine ⟨U,hu,hv,hw.trans ?_⟩
  unfold islandErr
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (by positivity)

theorem inflate_protection {Y : Alg (doubled d)} {ε η ε' : ℝ}
    (hp : (f.patch i).PosSemidef) (hε : ε ≤ ε') (hy : Protects g f i b ε η Y) :
    Protects g f i b ε' η Y := by
  refine ⟨hy.1,hy.2.1,fun side T hs => ?_⟩
  have hh := hy.2.2 side T hs
  have hu := quad_pos hp T
  split_ifs at hh ⊢
  · exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hε _) hu).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hε) hu)⟩
  · exact hh

theorem frame_ready {Q q : ℝ} {t : PerRates}
    (hf : FrameInputs g W f t islandCap θ C c A B H Q q)
    (h₀ : Prepared h (junctionWidth h) A B (correctionErr Q q (junctionWidth h))) :
    Oriented g f (tiny 67 (min c (1/8000)) h) (assembledError A B Q q h) := by
  intro i b
  obtain ⟨X,hx⟩ := both_orientations h₀ hf.localCuts i b
  refine ⟨X, inflate_protection (hf.exterior.positive _) ?_ hx⟩
  unfold tiny
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (by positivity)

theorem collect_inputs (I : Inputs) : Material := by
  intro d₀ r J z β hβ C₀ hC₀
  let M := max C₀ (4*recordK 10000*67)
  have hcm : C₀ ≤ M := le_max_left .. 
  obtain ⟨C,c,A,B,H,Q,q,t,n₀,hC,hc,ha,hb,_,hQ,hq,hm⟩ :=
    I.realize d₀ r J z β hβ islandCap M (hC₀.trans hcm)
  have hc' : C₀ ≤ C := hcm.trans hC
  refine ⟨C,min c (1/8000),67,assembledError A B Q q,t,n₀,hc',lt_min hc (by norm_num),
    by norm_num,(le_max_right ..).trans hC,eta_late A B Q hq,?_⟩
  filter_upwards [hm,prepared_eventually ha hb hQ hq] with h ht h₀
  refine ⟨eta_nonnegative hQ h,?_⟩
  intro L hL n g e F hF
  obtain ⟨f,hf⟩ := ht L hL n g e F hF
  exact ⟨f,hf.perimeter,hf.exterior,islands_slow (by linarith) hf.islands,
    hf.records,hf.flags,hf.replace,frame_ready hf h₀⟩

theorem theoremB_of_inputs (I : Inputs) : TheoremB_statement :=
  from_material I.grid (collect_inputs I)

example : TwoD.J.Inputs → TheoremB_statement := TwoD.J.theoremB_of_inputs

end TwoD.J
