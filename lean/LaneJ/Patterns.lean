import LaneJ.Spacing

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

set_option maxHeartbeats 800000
variable {L n h : ℕ} {hn : 100 ∣ n}

theorem member_block (hn : 100 ∣ n) (b : GroupIdx n) (i : Torus 100) :
    block (memberAt hn b i) = (b.1.val,b.2.val) := by
  simp only [block,memberAt,Prod.mk.injEq]
  omega

theorem member_group {b c : GroupIdx n} {i j : Torus 100}
    (h : memberAt hn b i = memberAt hn c j) : b = c := by
  have he := congrArg block h
  rw [member_block,member_block] at he
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

theorem member_inj (hn : 100 ∣ n) (b : GroupIdx n) : Function.Injective (memberAt hn b) := by
  intro x y h
  simp only [memberAt,Prod.mk.injEq,Fin.mk.injEq,Nat.add_left_cancel_iff] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem members_count (hn : 100 ∣ n) (b : GroupIdx n) : (members hn b).length = 10000 :=
  List.length_ofFn

theorem members_unique (hn : 100 ∣ n) (b : GroupIdx n) : (members hn b).Nodup := by
  apply List.nodup_ofFn.mpr
  exact (member_inj hn b).comp position.injective

theorem members_iff {x : Torus n} {b : GroupIdx n} :
    x ∈ members hn b ↔ block x = (b.1.val,b.2.val) := by
  rw [members,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact member_block .. 
  · intro he
    let p : Torus 100 := (⟨x.1.val%100,by omega⟩,⟨x.2.val%100,by omega⟩)
    refine ⟨position.symm p,?_⟩
    rw [position.apply_symm_apply]
    simp only [block,Prod.mk.injEq] at he
    simp only [memberAt,p,Prod.ext_iff,Fin.ext_iff]
    omega

theorem members_cover (hn : 100 ∣ n) (x : Torus n) : ∃ b : GroupIdx n, x ∈ members hn b := by
  obtain ⟨m,hm⟩ := hn
  exact ⟨(⟨x.1.val/100,by omega⟩,⟨x.2.val/100,by omega⟩),members_iff.mpr rfl⟩

theorem members_block (hn : 100 ∣ n) (b : GroupIdx n) : inBlock (members hn b).toFinset := by
  intro x hx y hy
  exact (members_iff.mp (List.mem_toFinset.mp hx)).trans
    (members_iff.mp (List.mem_toFinset.mp hy)).symm

theorem lost_mem {r : RecIdx} {b : GroupIdx n} {x : Torus n} (h : x ∈ lostGroup hn b r) :
    x ∈ members hn b := by
  cases r with
  | none => exact List.mem_toFinset.mp h
  | some j =>
    simp only [lostGroup,singleLoss] at h
    split at h
    · rw [Finset.mem_singleton.mp h]
      exact members_iff.mpr (member_block ..)
    · simp at h

theorem single_unique {j : Fin (10000+1)} {b : GroupIdx n} {x y : Torus n}
    (hx : x ∈ singleLoss hn b j) (hy : y ∈ singleLoss hn b j) : x = y := by
  unfold singleLoss at hx hy
  split at hx <;> simp_all

theorem good_sparse {p : Finset (GroupIdx n)} {r : GroupIdx n → RecIdx}
    (hr : ∀ i ∈ p, r i ≠ none) : sparse (patternAt hn p r) := by
  intro x hx y hy he
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b,_,hy⟩ := Finset.mem_biUnion.mp hy
  rw [members_iff.mp (lost_mem hx),members_iff.mp (lost_mem hy)] at he
  have hab : a = b := Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  subst b
  cases hj : r a with
  | none => exact (hr a ha hj).elim
  | some j =>
    rw [hj] at hx hy
    exact single_unique (j := j) hx hy

theorem forced_insert (hn : 100 ∣ n) (p : Finset (GroupIdx n))
    (r : GroupIdx n → RecIdx) (a : GroupIdx n) :
    fullLoss hn a (patternAt hn (insert a p) r) = fullLoss hn a (patternAt hn p r) := by
  rw [fullLoss,fullLoss,patternAt,patternAt,Finset.biUnion_insert]
  ext x
  simp only [Finset.mem_union,List.mem_toFinset]
  exact ⟨fun h => h.elim (fun k => k.elim (fun hx => Or.inr (lost_mem hx)) Or.inl) Or.inr,
    fun h => h.imp_left Or.inr⟩

theorem good_patterns (g : Mesh L n h) (hh : 0 < h) (b : Bool)
    {p : Finset (GroupIdx n)} {r : GroupIdx n → RecIdx} (hr : ∀ i ∈ p, r i ≠ none) :
    Pattern h islandCap (erased g b (patternAt hn p r)) ∧
    ∀ i, Pattern h islandCap (erased g b (fullLoss hn i (patternAt hn p r))) := by
  have hs := good_sparse (hn := hn) hr
  refine ⟨?_,fun i => spacing g hh b hs (members_block hn i)⟩
  simpa using spacing g hh b hs (show inBlock (∅ : Finset (Torus n)) by simp [inBlock])

theorem mesh_count (g : Mesh L n h) (hh : 0 < h) :
    Fintype.card (GroupIdx n) ≤ L^2 := by
  let i : Fin n := ⟨0,g.count⟩
  have hm := (g.hor.margin i).2
  have hw := g.hor.len i
  have h1 : n-1-i.val ≤ 600*h*(n-1-i.val) := Nat.le_mul_of_pos_left _ (by omega)
  have h0 : i.val = 0 := rfl
  have hn : n/100 ≤ L := by omega
  simpa [GroupIdx,Torus,pow_two] using Nat.mul_le_mul hn hn

end TwoD.J
