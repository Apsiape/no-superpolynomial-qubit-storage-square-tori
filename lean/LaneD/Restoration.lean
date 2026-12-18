import LaneD.CutBound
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

open Real
variable {a c : Fin h.count → Bool} {F : Tests d} {z : ℂ} {Q : Op (Config d × κ)} {M s : ℝ}

theorem stage_error (hb : Bounded b β h) (hβ : 0 < β) (hz : |z.re| ≤ s₀ b)
    (hm : 0 ≤ M) (he : UniformTrack z β (energy h) Q F M) (hc : CutSet h I a c) :
    StageError (β • energy h) (cutBase β h a) (restored β h a c) z Q (2*π)
      (I.card * termCost b * M) := by
  constructor
  · intro u
    rw [restored,cut_packet,cut_packet,packet_sub]
    exact track_packet hb hβ hz hm he (cut_few hc) u
  · intro t ht u
    rw [mix_packet,← packet_one β h,packet_sub,packet_one β h]
    exact track_packet hb hβ hz hm he (mix_few hc ht) u

def cutU (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  leftFlow (genA (cutBase β h a) (restored β h a c)) 1

def cutF (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  rightFlow (genB (cutBase β h a) (restored β h a c)) 1

def gatePrice (b : Bounds) (s : ℝ) (n : ℕ) :=
  cutPrice s (cutMass b n) (2*π) * (n*termCost b)

theorem gatePrice_nn (b : Bounds) (s : ℝ) (n : ℕ) : 0 ≤ gatePrice b s n :=
  mul_nonneg (cutPrice_nn _ (cutMass_nn _ _) _) (mul_nonneg (by positivity) (termCost_nn _))

theorem cut_track (hb : Bounded b β h) (hβ : 0 < β) (hz : z.re = s)
    (hs : 0 ≤ s) (hs' : s ≤ s₀ b) (hm : 0 ≤ M)
    (he : UniformTrack z β (energy h) Q F M) (hc : CutSet h I a c) :
    Tracked z (β • energy h) Q (cutU β h a c) (gatePrice b s I.card * M) := by
  let _ := config_ne d
  have ht := stage_error hb hβ (by rw [hz,abs_of_nonneg hs];exact hs') hm he hc
  have ha := track_U (cut_corridor hb hc hs hs') hz
    (by positivity : 0 ≤ 2*π) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (termCost_nn b)) hm) ht
  rw [gatePrice,mul_assoc]
  exact ha

structure RestoreData (H K J U F R : Op ι) (s W : ℝ) : Prop where
  unit : U ∈ unitary (Op ι)
  inv : F * R = 1
  factor : boltz (1/2) J = U * boltz (1/2) K * F
  left : ‖kick H s U‖ ≤ W
  adj : ‖kick H s Uᴴ‖ ≤ W
  right : ‖kick H s F‖ ≤ W
  back : ‖kick H s R‖ ≤ W
  norm : ‖F‖ ≤ W
  invnorm : ‖R‖ ≤ W

theorem restoration (hb : Bounded b β h) (hc : CutSet h I a c) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) :
    RestoreData (β • energy h) (cutBase β h a) (cutBase β h c) (cutU β h a c) (cutF β h a c)
      (cutF β h a c)⁻¹ s (wall s (cutMass b I.card)) := by
  let _ := config_ne d
  have h0 := cut_corridor hb hc hs hs'
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hu : cutU β h a c ∈ unitary (Alg d) := cut_unitary h0.base h0.term 1
  have hF : IsUnit (cutF β h a c) := right_unit (genB_cont h0.base h0.term) 1
  refine ⟨hu,inv_r hF,?_,wall_left h0 ht,?_,wall_right h0 ht,wall_right_inv h0 ht,
    (wall_norm h0 ht).1,(wall_norm h0 ht).2⟩
  · have hf := cut_factor h0.base h0.term 1
    rwa [one_smul,show cutBase β h a + restored β h a c = cutBase β h c by
      rw [restored,add_sub_cancel]] at hf
  · rw [← Matrix.inv_eq_left_inv (show (cutU β h a c)ᴴ * cutU β h a c = 1 from hu.1)]
    exact wall_left_inv h0 ht

theorem restore_join {H K J L U V P T R B : Op ι} {W : ℝ}
    (h1 : RestoreData H K J U P R s W) (h2 : RestoreData H J L V T B s W) :
    RestoreData H K L (V*U) (P*T) (B*R) s (W*W) := by
  have hw := (norm_nonneg _).trans h1.norm
  refine ⟨Submonoid.mul_mem _ h2.unit h1.unit,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc T,h2.inv,one_mul,h1.inv]
  · rw [h2.factor,h1.factor];simp only [mul_assoc]
  · rw [kick_product]
    exact (norm_mul_le _ _).trans (mul_le_mul h2.left h1.left (norm_nonneg _) hw)
  · rw [conjTranspose_mul,kick_product]
    exact (norm_mul_le _ _).trans (mul_le_mul h1.adj h2.adj (norm_nonneg _) hw)
  · rw [kick_product]
    exact (norm_mul_le _ _).trans (mul_le_mul h1.right h2.right (norm_nonneg _) hw)
  · rw [kick_product]
    exact (norm_mul_le _ _).trans (mul_le_mul h2.back h1.back (norm_nonneg _) hw)
  · exact (norm_mul_le _ _).trans (mul_le_mul h1.norm h2.norm (norm_nonneg _) hw)
  · exact (norm_mul_le _ _).trans (mul_le_mul h2.invnorm h1.invnorm (norm_nonneg _) hw)

end TwoD.D
