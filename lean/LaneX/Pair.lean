import LaneX.Pull
import LaneX.Branches

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (posSquare bracketB rotation Trial Auxiliary before Placed SectorCuts CutTests
  trialLo trialHi fullInput branch Axes)
set_option maxHeartbeats 160000
variable {a s t : Finset (Torus L)} {X Y U V H G : Alg e} {P : Alg (doubled e)}
variable {T : Trial e} {M : TwoD.J.Auxiliary e} {u k : ℕ} {α : Axes (Torus L)}

def pairedState (a : Finset (Torus L)) (P : Alg (doubled e)) (A B F G D : Alg e) :=
  amp B (merge a P (amp A (posSquare F)) (amp G (posSquare D)))

def extension (a : Finset (Torus L)) (P : Alg (doubled e)) (A B F G D : Alg e) :=
  amp (vis e B * hid e (Fᴴ*A)) (P * wire e a (amp G (posSquare D)))

theorem square_pos (X : Op ι) : 0 ≤ posSquare X :=
  (posSemidef_self_mul_conjTranspose X).nonneg

theorem square_on {s : Finset S} {X : Alg d} (hx : Supported d s X) :
    Supported d s (posSquare X) := sup_mul hx (sup_star hx)

theorem amp_pos (V : Op ι) {X : Op ι} (hx : 0 ≤ X) : 0 ≤ amp V X :=
  (hx.posSemidef.mul_mul_conjTranspose_same V).nonneg

theorem pair_positive (hp : Cup e s P) (hy : Supported e sᶜ Y) (hv : Supported e sᶜ V)
    (a : Finset (Torus L)) (A B F : Alg e) :
    0 ≤ pairedState a P A B F V Y ∧ 0 ≤ extension a P A B F V Y :=
  ⟨amp_pos _ (merge_pos hp (support_amp hv (square_on hy)) _
    (amp_pos _ (square_pos _)) (amp_pos _ (square_pos _))),
    amp_pos _ (packet_pos hp (support_amp hv (square_on hy)) _ (amp_pos _ (square_pos _)))⟩

theorem extension_face (ha : U.IsHermitian) (a : Finset (Torus L)) (P : Alg (doubled e))
    (B F G D : Alg e) :
    keep (doubled e) (face L) (extension a P U B F G D) =
      vis e (pairedState a P U B F G D) := by
  rw [extension,compose_amp,keep_amp (vis_sup B),keep_cancel (hid_sup _) (face_rear _)]
  have he : (hid e (Fᴴ*U))ᴴ * hid e (Fᴴ*U) = hid e (amp U (posSquare F)) := by
    unfold hid
    rw [← wire_star,← map_mul,conjTranspose_mul,conjTranspose_conjTranspose,amp,ha.eq]
    simp only [posSquare,mul_assoc]
  rw [he,pairedState]
  unfold vis
  rw [wire_amp ∅ B]
  exact congrArg (amp (wire e ∅ B)) (show_merge a P (amp U (posSquare F))
    (amp G (posSquare D))).symm

theorem extension_old (hp : Cup e s P) (hs : s ⊆ a) (hu : Supported e a U)
    (hf : Supported e a X) (hv : Supported e t V) (ht : Disjoint t a) (G D : Alg e) :
    keep (doubled e) (ports a Finset.univ) (extension a P U V X G D) =
      wire e a (amp (V*(Xᴴ*U)) (amp G (posSquare D))) := by
  have he : vis e V * hid e (Xᴴ*U) = wire e a (V*(Xᴴ*U)) := by
    rw [map_mul (wire e a),wire_vis hv ht,wire_hid (sup_mul (sup_star hf) hu) (Finset.Subset.refl _)]
  rw [extension,he,keep_amp (wire_univ _ _),keep_right (wire_univ _ _),hp.old a hs,
    one_mul,wire_amp a (V*(Xᴴ*U))]

theorem band_transpose {l u : ℝ} {X Y : Op ι} (h : OrderBand l u Xᵀ Yᵀ) :
    OrderBand l u X Y := by
  have ht {A B : Op ι} (h : Aᵀ ≤ Bᵀ) : A ≤ B := by
    rw [Matrix.le_iff,← transpose_sub] at h
    rw [Matrix.le_iff]
    simpa using h.transpose
  constructor
  · exact ht (by rw [transpose_smul]; exact h.1)
  · exact ht (by rw [transpose_smul]; exact h.2)

theorem pair_tests (hp : Cup e s P) (hv : Supported e sᶜ M.FB) (hw : Supported e sᶜ M.HB)
    (hx : Supported e sᶜ (before T h u H)) (hy : Supported e sᶜ (T.Fr*H))
    (a : Finset (Torus L)) {ε x : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ht : CutTests h u T M H ε x) :
    OrderBand ((trialLo h u ε x)^2*(1-ε)) ((trialHi h u ε x)^2*(1+ε))
      (pairedState a P M.A0 (M.B0*M.GC) M.FA M.FB (before T h u H))
      (pairedState a P M.A0 (M.B0*M.GC) M.HA M.HB (T.Fr*H)) := by
  have hl : 0 ≤ trialLo h u ε x := by unfold trialLo; split; linarith; positivity
  have hu : 0 ≤ trialHi h u ε x := by unfold trialHi; split <;> positivity
  have hf := band_transpose (order_bridge.mp ht.first)
  have hc := band_amp M.FB (order_bridge.mp ht.clean)
  have hg := band_chain hl hu hc (band_close.mpr ht.second)
  rw [pow_two,pow_two,mul_assoc,mul_assoc (trialHi h u ε x)]
  exact band_amp _ (merge_order hp (support_amp hv (square_on hx)) (support_amp hw (square_on hy))
    a hl hu (amp_pos _ (square_pos _)) (amp_pos _ (square_pos _)) hf hg)

end TwoD.X
