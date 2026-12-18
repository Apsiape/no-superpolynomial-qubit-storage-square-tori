import LaneB.RowRecordError

/- Adapted from the accepted lane A, J4, LaneJ/Tile.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

variable {U V D : Alg d} {e r : ℝ}
set_option maxHeartbeats 1200000

def mixRow (v : Finset S) (U A : Alg d) (a : ℝ) := U + (1/2-a) • (keep d v A - U)

def piece (v u : Finset S) (D U V A B : Alg d) : Tile (Alg d) :=
  ⟨D,mixRow v U B,mixRow u V A,A,B⟩

def rowFace (v : Finset S) (D U B : Alg d) : Face (Alg d) := ⟨D,U,keep d v B - U⟩

structure PatchPair (s v u : Finset S) (e r : ℝ) (D U V A B : Alg d) : Prop where
  su : Supported d s U
  sv : Supported d s V
  sa : Supported d s A
  sb : Supported d s B
  pu : 0 ≤ U
  pv : 0 ≤ V
  pa : 0 ≤ A
  pb : 0 ≤ B
  fu : keep d v U = U
  fv : keep d u V = V
  du : keep d u U = D
  dv : keep d v V = D
  ax : Close e (keep d v A) U
  ay : Close r (keep d u A) V
  bx : Close r (keep d v B) U
  by' : Close e (keep d u B) V

theorem patch_swap (h : PatchPair s v u e r D U V A B) : PatchPair s u v e r D V U B A :=
  ⟨h.sv,h.su,h.sb,h.sa,h.pv,h.pu,h.pb,h.pa,h.fv,h.fu,h.dv,h.du,h.by',h.bx,h.ay,h.ax⟩

theorem keep_nn (v : Finset S) (hp : 0 ≤ X) : 0 ≤ keep d v X :=
  (keep_pos d v X (Matrix.nonneg_iff_posSemidef.mp hp)).nonneg

theorem keep_idem (v : Finset S) (A : Alg d) : keep d v (keep d v A) = keep d v A :=
  keep_fixed (keep_support ..)

theorem price_ge (m : ℕ) : 1 ≤ price m := by
  unfold price
  exact le_add_of_nonneg_right (by positivity)

theorem price_control {a : ℝ} {m : ℕ} (ha : 0 ≤ a) (h : a ≤ allowance m) :
    |1/2-a| ≤ price m := by
  unfold allowance bias at h
  unfold price
  rw [abs_le]
  have hp := (show 0 ≤ ((m:ℝ)+1)*2^m by positivity)
  constructor <;> linarith

theorem mix_close {a : ℝ} (h : Close e (keep d v A) U) :
    Close (|1/2-a| *e) (mixRow v U A a) U :=
  signed_error U (keep d v A - U) e (1/2-a) (by rwa [add_sub_cancel])

theorem mix_support (v : Finset S) (hu : Supported d s U) (ha : Supported d s A) (a : ℝ) :
    Supported d s (mixRow v U A a) :=
  sup_add hu (sup_smul _ (sup_sub (keep_restrict _ ha) hu))

theorem mix_fixed (h : keep d v U = U) (A : Alg d) (a : ℝ) :
    keep d v (mixRow v U A a) = mixRow v U A a := by
  simp only [mixRow,map_add,map_smul,map_sub,keep_idem,h]

theorem tile_ext (h : PatchPair s v u e r D U V A B) (b : ℝ) :
    Close (|1/2-b| *e) (keep d v (mixRow u V A b)) D := by
  have he := close_map (keep_pos d u) h.ax
  rw [h.du,keep_comm] at he
  rw [mixRow,map_add,map_smul,map_sub,h.dv]
  exact signed_error D (keep d v (keep d u A) - D) _ _ (by rwa [add_sub_cancel])

theorem patch_row (h : PatchPair s v u e r D U V A B) {m : ℕ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (hs : price m * r ≤ 1) (ht : price m * e ≤ 1) :
    Row s v (price m*e) (allowance m) (piece v u D U V A B) (rowFace v D U B) := by
  have hD : Supported d s D := h.du ▸ keep_restrict u h.su
  have pD : 0 ≤ D := h.du ▸ keep_nn u h.pu
  have fD : keep d v D = D := by rw [← h.dv,keep_idem]
  have h0 : 0 ≤ price m*e := mul_nonneg (by linarith [price_ge m]) he
  have he1 : e ≤ price m*e := le_mul_of_one_le_left he (price_ge _)
  have hr1 : r ≤ price m*r := le_mul_of_one_le_left hr (price_ge _)
  have hd : Close 0 D D := by simp [Close,psd_iff]
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨hD,pD,?_⟩
    change Estimate _ _ _ D (keep d v D) D
    rw [fD]
    exact estimate_same hD hD pD hd (by norm_num) h0
  · intro a ha ham
    have hp := (mul_le_mul_of_nonneg_right (price_control ha ham) hr).trans hs
    have he' := estimate_same h.su (mix_support v h.su h.sb a) h.pu (mix_close h.bx) hp h0
    refine ⟨he'.sx,he'.px,?_⟩
    change Estimate _ _ _ U (keep d v (mixRow v U B a)) (mixRow v U B a)
    rwa [mix_fixed h.fu]
  · intro b hb hbm
    have hp := (mul_le_mul_of_nonneg_right (price_control hb hbm) hr).trans hs
    have he' := estimate_same h.sv (mix_support u h.sv h.sa b) h.pv (mix_close h.ay) hp h0
    have hc := mul_le_mul_of_nonneg_right (price_control hb hbm) he
    exact ⟨he'.sx,he'.px,estimate_close hD (keep_restrict v he'.sx) pD (tile_ext h b)
      (hc.trans ht) hc⟩
  · exact ⟨h.sa,h.pa,estimate_close h.su (keep_restrict v h.sa) h.pu h.ax (he1.trans ht) he1⟩
  · refine ⟨h.sb,h.pb,?_⟩
    change Estimate _ _ _ U (keep d v B) (U+(keep d v B-U))
    rw [add_sub_cancel]
    exact estimate_same h.su (keep_restrict v h.sb) h.pu h.bx (hr1.trans hs) h0

end TwoD.B
