import LaneB.CutLevels
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


def breaksSet (s t : Finset S) := ¬(t ⊆ s ∨ t ⊆ sᶜ)

def retainSide (F : Interaction d) (s : Finset S) (i : Fin F.count) :=
  decide (¬breaksSet s (F.supp i))

def parted (F : Interaction d) (s : Finset S) := prune F (retainSide F s)

def cutPart (a : Axes S) (r k : ℕ) (lo : Bool) :=
  Finset.univ.filter (cutLevel a r k lo)

theorem cutPart_iff (x : S) {a : Axes S} {lo : Bool} :
    x ∈ cutPart a r k lo ↔ cutLevel a r k lo x := by simp [cutPart]

theorem break_points {s t : Finset S} (ht : breaksSet s t) :
    (∃ x ∈ t, x ∈ s) ∧ (∃ y ∈ t, y ∉ s) := by
  unfold breaksSet at ht
  constructor
  · by_contra! he
    exact ht (Or.inr (fun x hx => Finset.mem_compl.mpr (he x hx)))
  · by_contra! he
    exact ht (Or.inl he)

theorem radial_motion (ha : Axial a o) {x y : Torus L} {t : ℕ}
    (hxy : torusDist x y ≤ t) (lo : Bool) :
    radialGap a r k lo y ≤ radialGap a r k lo x + 301*t := by
  have h := axial_shift ha hxy
  cases lo <;> simp only [radialGap,offset,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem crossing_gap (ha : Axial a o) {s : Finset (Torus L)} {lo : Bool} {t : ℕ}
    (hb : breaksSet (cutPart a r k lo) s)
    (ht : ∀ x ∈ s, ∀ y ∈ s, torusDist x y ≤ t) {x : Torus L} (hx : x ∈ s) :
    radialGap a r k lo x ≤ 301*t := by
  obtain ⟨⟨y,hy,hy'⟩,z,hz,hz'⟩ := break_points hb
  rw [cutPart_iff] at hy' hz'
  have hu := axial_shift ha (ht x hx y hy)
  have hv := axial_shift ha (ht x hx z hz)
  cases lo <;> simp only [cutLevel,radialGap,offset,ite_true,Bool.false_eq_true,ite_false,
    highEdge,lowEdge] at hy' hz' ⊢ <;> omega

def rowCap (H : ℝ) := (301*⌈H⌉₊+1)*16*⌈H⌉₊

def sight (k i : ℕ) := (k+i)/1000

def cutIndices (F : Interaction d) (s : Finset S) :=
  Finset.univ.filter fun i => breaksSet s (F.supp i)

theorem sheet_diam {F : Interaction e} (hf : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (i : Fin F.count) (x) (hx : x ∈ F.supp i) (y) (hy : y ∈ F.supp i) :
    torusDist x y ≤ ⌈H⌉₊ :=
  Nat.cast_le.mp (((hf.2 i).2 x hx y hy).trans (Nat.le_ceil _))

theorem cut_rows (ha : Axial a o) {F : Interaction e} (hf : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (hk : 10000*(⌈H⌉₊+1) ≤ k) (lo : Bool) (r : ℕ) :
    let I := cutIndices F (cutPart a r k lo)
    ∃ b : Fin F.count → ℕ, PerBin b I (rowCap H) ∧
      (∀ i ∈ I, ballOn (F.supp i) (sight k (b i)) ⊆ cutZone a r k lo) ∧
      (∀ i ∈ I, ∀ y ∈ F.supp i, offset (a.R y) r ≤ 2*(k+b i) ∧ a.d y ≤ 2*(k+b i)) := by
  intro I
  have hp (i : Fin F.count) (hi : i ∈ I) :
      breaksSet (cutPart a r k lo) (F.supp i) := (Finset.mem_filter.mp hi).2
  have hq (i : Fin F.count) : ∃ x : Torus L, i ∈ I → x ∈ F.supp i := by
    by_cases hi : i ∈ I
    · obtain ⟨x,hx,_⟩ := (break_points (hp i hi)).1
      exact ⟨x,fun _ => hx⟩
    · exact ⟨o,fun h => (hi h).elim⟩
  choose x hx using hq
  have hb (i : Fin F.count) (hi : i ∈ I) :=
    crossing_gap ha (hp i hi) (sheet_diam hf i) (hx i hi)
  refine ⟨fun i => a.d (x i),count_by_site hf (fun m => crossingRow a r k lo m (301*⌈H⌉₊))
    (fun m => crossing_card ha _ _ _ _ _) (fun i hi =>
      ⟨x i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hb i hi⟩,hx i hi⟩),?_,?_⟩
  · intro i hi y hy
    obtain ⟨z,hz,hzy⟩ := (Finset.mem_filter.mp hy).2
    change torusDist z y ≤ sight k (a.d (x i)) at hzy
    have hxy := (torus_triangle (x i) z y).trans
      (Nat.add_le_add (sheet_diam hf i _ (hx i hi) _ hz) hzy)
    have hd := (axial_shift ha hxy).2.2.1
    have hm := radial_motion (r := r) (k := k) ha hxy lo
    have ht := hb i hi
    unfold sight at hd hm
    have hg := buffer_of_gap (a := a) (x := y) (k := k) (r := r) (lo := lo)
      (by omega) (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg.2.2,hg.1,hg.2.1⟩
  · intro i hi y hy
    have ht := crossing_gap ha (hp i hi) (sheet_diam hf i) hy
    have hd := (axial_shift ha (sheet_diam hf i _ (hx i hi) _ hy)).2.2.2
    cases lo <;> simp only [radialGap,offset,ite_true,Bool.false_eq_true,ite_false] at ht ⊢ <;> omega

theorem cut_reach (ha : Axial a o) {F : Interaction e} {I : Finset (Fin F.count)}
    {b : Fin F.count → ℕ} (hr : ∀ i ∈ I, ∀ y ∈ F.supp i,
      offset (a.R y) r ≤ 2*(k+b i) ∧ a.d y ≤ 2*(k+b i))
    {D M t : ℝ} (hd : 0 ≤ D) (ht : (k:ℝ) ≤ D*|t|) :
    ∃ x y p q : Torus L, ∀ i ∈ I, (b i:ℝ) ≤ M*(1+|t|) →
      F.supp i ⊆ fourAt x y p q ⌈(4*(D+M))*(1+|t|)⌉₊ := by
  let j := ⌈(4*(D+M))*(1+|t|)⌉₊
  obtain ⟨x,y,p,q,hf⟩ := axial_four ha r (j/2)
  refine ⟨x,y,p,q,?_⟩
  intro i hi hb u hu
  have hs : 4*(k+b i) ≤ j := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    linarith
  have hg := hr i hi u hu
  have h := hf u (by omega) (by omega)
  have hj : 2*(j/2) ≤ j := by omega
  simp only [fourAt,ballOn,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton,exists_eq_left] at h ⊢
  exact h.imp (Or.imp (Or.imp (fun e => e.trans hj) (fun e => e.trans hj))
    (fun e => e.trans hj)) (fun e => e.trans hj)

end TwoD.B

