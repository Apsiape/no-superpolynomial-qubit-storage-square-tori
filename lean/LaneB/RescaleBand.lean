import LaneB.ScalarOffsets
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

def shiftFactor (t c : ℝ) := Real.exp (-(1/2)*t) * c * Real.exp (-(1/2)*t)

def rebased (m : BandModel e Z v) (t c : ℝ) :
    BandModel e Z (rescaleSplit v (shiftFactor t c)) where
  coord := m.coord
  interaction := stripped m.interaction
  K := m.K + t • (1 : Op (Fin v.z))
  entrance := m.entrance
  exit := c • m.exit

theorem rebased_right (t c : ℝ) :
    Dr (rebased m t c) = c • Dr m := by
  change (Matrix.of fun i j : JointSpace v.j v.z v.y =>
    if i.1.1 = j.1.1 then (c • m.exit) (i.1.2,i.2) (j.1.2,j.2) else 0) = c • Dr m
  ext i j
  simp only [Dr,Matrix.of_apply,Matrix.smul_apply]
  split <;> simp

theorem rebased_trace (t c : ℝ) :
    fillExit _ (Dr (rebased m t c)) = c • fillExit v (Dr m) := by
  rw [rebased_right]
  change liftR (Fin v.y) (trOut (c • Dr m)) = c • liftR (Fin v.y) (trOut (Dr m))
  rw [trOut_smul]
  exact map_smul ((liftC _).restrictScalars ℝ) c _

theorem rebased_choices {t c : ℝ} {D : VisibleOp v}
    (hd : fourChoices (rebased m t c) D) :
    ∃ E : VisibleOp v, fourChoices m E ∧ D = c • E := by
  rcases hd with h|h|h|h
  · refine ⟨_,Or.inl rfl,?_⟩
    rw [h,rebased_right,mul_smul_comm]
    rfl
  · refine ⟨_,Or.inr (Or.inl rfl),?_⟩
    rw [h,rebased_trace,mul_smul_comm]
    rfl
  · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),h.trans (rebased_right _ _)⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),h.trans (rebased_trace _ _)⟩

theorem rescale_tests {t c : ℝ} (hc : 0 < c) (ht : jointTests a H m) :
    jointTests a H (rebased m t c) := by
  intro D hd x j T hs
  obtain ⟨E,hE,rfl⟩ := rebased_choices hd
  have he := psd_iff.mp (ht E hE x j T hs)
  rw [psd_iff,mul_smul_comm,smul_mul_assoc,smul_comm _ c]
  exact smul_le_smul_of_nonneg_left he hc.le

theorem rebased_gram {t c : ℝ} (hf : BandForm a o h r k H m) :
    let u := rescaleSplit v (shiftFactor t c)
    let b := rebased m t c
    u.split = legZ u (boltz (1/2) b.K) * (Dl b * Dr b) * (legZ u (boltz (1/2) b.K))ᴴ := by
  intro u b
  have he : legZ v (boltz (1/2) (m.K + t • 1)) = Real.exp (-(1/2)*t) • legZ v (boltz (1/2) m.K) := by
    rw [boltz_shift]
    exact map_smul ((bothSides (ι := Fin v.z) (Fin v.j) (Fin v.y)).restrictScalars ℝ) _ _
  change shiftFactor t c • v.split =
    legZ v (boltz (1/2) (m.K + t • 1)) * (Dl m * Dr (rebased m t c)) *
      (legZ v (boltz (1/2) (m.K + t • 1)))ᴴ
  rw [he,rebased_right,hf.separated]
  simp only [conjTranspose_smul,star_trivial,mul_smul_comm,smul_mul_assoc,smul_smul,shiftFactor]
  congr 1
  ring

theorem shift_sheet (hf : BandForm a o h r k H m) (t : ℝ) :
    TwoD.J.onSheet m (m.K + t • 1) = energy m.interaction + t • 1 := by
  have h1 : Supported e Z (energy m.interaction) := by
    rw [← hf.isolated.2]; exact ⟨_,rfl⟩
  have h2 := supported_scale (support_one e Z) t
  have hs : Supported e Z (energy m.interaction + t • 1) :=
    support_iff_miss.mpr fun x hx i j =>
      (support_iff_miss.mp h1 x hx i j).add_left (support_iff_miss.mp h2 x hx i j)
  have he := sheet_read m hs
  rw [map_add,← hf.isolated.2,read_sheet,
    show bandRead m (t • 1) = t • bandRead m 1 from map_smul ((bandRead m).restrictScalars ℝ) _ _,
    read_one,hf.isolated.2] at he
  exact he

end TwoD.B

