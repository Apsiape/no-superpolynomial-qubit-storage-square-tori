import LaneJ.Inputs

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h}

def Cover (m : ℕ) (s : Finset (Torus L)) :=
  ∃ t : Finset (Finset (Torus L)), t.card ≤ m ∧ (∀ r ∈ t, Rectangle r) ∧ t.biUnion id = s

theorem cover_union {a b : ℕ} {s t : Finset (Torus L)} (hs : Cover a s) (ht : Cover b t) :
    Cover (a+b) (s ∪ t) := by
  obtain ⟨x,hx,px,ex⟩ := hs
  obtain ⟨y,hy,py,ey⟩ := ht
  exact ⟨x ∪ y,(Finset.card_union_le _ _).trans (Nat.add_le_add hx hy),
    fun r hr => (Finset.mem_union.mp hr).elim (px r) (py r), by rw [Finset.union_biUnion,ex,ey]⟩

theorem cover_rect (L a b c d : ℕ) : Cover 1 (rect L a b c d) :=
  ⟨{rect L a b c d},by simp,by simp [Rectangle]; exact ⟨a,b,c,d,rfl⟩,by simp⟩

theorem cover_all {I : Type} (s : Finset I) {f : I → Finset (Torus L)} {a b : ℕ}
    (hs : s.card ≤ a) (hf : ∀ i, Cover b (f i)) : Cover (a*b) (s.biUnion f) := by
  suffices Cover (s.card*b) (s.biUnion f) by
    obtain ⟨x,hx,px,ex⟩ := this
    exact ⟨x,hx.trans (Nat.mul_le_mul_right _ hs),px,ex⟩
  clear hs
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.biUnion_insert, Nat.succ_mul, add_comm]
    exact cover_union (hf i) ih

theorem cover_cell (g : Mesh L n h) (i : Torus n) : Cover 2 (trimmed g i) := by
  have e : trimmed g i =
      rect L ((g.hor.pt i.1).val+40*h) (g.hor.stop i.1-40*h)
        (g.ver.pt i.2).val (g.ver.stop i.2) ∪
      rect L (g.hor.pt i.1).val (g.hor.stop i.1)
        ((g.ver.pt i.2).val+40*h) (g.ver.stop i.2-40*h) := by
    ext x
    simp [trimmed,rect,here,inside]
    omega
  rw [e]
  exact cover_union (cover_rect ..) (cover_rect ..)

def startPart (a : Fin L) (r : ℕ) (i : Fin 3) := a.val+L-r-i.val*L
def endPart (a : Fin L) (r : ℕ) (i : Fin 3) := a.val+L+r-i.val*L

theorem patch_split (a : Fin L) (r : ℕ) (hr : 0 < r) (x : Fin L) :
    axisPatch a r x ↔ ∃ i : Fin 3, startPart a r i ≤ x.val ∧ x.val < endPart a r i := by
  simp only [axisPatch,forward,Fin.exists_fin_succ,startPart,endPart,Fin.val_zero,
    Fin.val_succ,Fin.exists_fin_zero, or_false,zero_mul]
  split_ifs <;> omega

theorem cover_vertex (g : Mesh L n h) (hh : 0 < h) (i : Torus n) : Cover 9 (vertex g i) := by
  let x := g.hor.pt i.1
  let y := g.ver.pt i.2
  let f : Fin 3 × Fin 3 → Finset (Torus L) := fun p =>
    rect L (startPart x (80*h) p.1) (endPart x (80*h) p.1)
      (startPart y (80*h) p.2) (endPart y (80*h) p.2)
  have he : vertex g i = Finset.univ.biUnion f := by
    ext z
    simp only [vertex,patchAt,patch_split _ _ (by omega : 0 < 80*h),Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_biUnion,Prod.exists,f,rect,x,y]
    aesop
  rw [he]
  exact cover_all (b := 1) (a := 9) _ (by simp) (fun p => cover_rect ..)

end TwoD.J
