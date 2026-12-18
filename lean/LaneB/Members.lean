import LaneB.FinishFlags
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

set_option maxHeartbeats 800000

/- Membership and coverage from lane A, J3, LaneJ/Patterns.lean. -/
def tileIndex (x : Torus n) := (x.1.val/100,x.2.val/100)

theorem member_block (hn : 100 ∣ n) (b : GroupIdx n) (i : Torus 100) :
    tileIndex (memberAt hn b i) = (b.1.val,b.2.val) := by
  simp only [tileIndex,memberAt,Prod.mk.injEq]
  omega

theorem member_group {b c : GroupIdx n} {i j : Torus 100}
    (h : memberAt hn b i = memberAt hn c j) : b = c := by
  have he := congrArg tileIndex h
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
    x ∈ members hn b ↔ tileIndex x = (b.1.val,b.2.val) := by
  rw [members,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact member_block .. 
  · intro he
    let p : Torus 100 := (⟨x.1.val%100,by omega⟩,⟨x.2.val%100,by omega⟩)
    refine ⟨position.symm p,?_⟩
    rw [position.apply_symm_apply]
    simp only [tileIndex,Prod.mk.injEq] at he
    simp only [memberAt,p,Prod.ext_iff,Fin.ext_iff]
    omega

theorem members_cover (hn : 100 ∣ n) (x : Torus n) : ∃ b : GroupIdx n, x ∈ members hn b := by
  obtain ⟨m,hm⟩ := hn
  exact ⟨(⟨x.1.val/100,by omega⟩,⟨x.2.val/100,by omega⟩),members_iff.mpr rfl⟩


theorem member_distinct {a b : GroupIdx n} (h : a ≠ b)
    {i : Torus n} (h₁ : i ∈ members hn a) (h₂ : i ∈ members hn b) : False := by
  have he := (members_iff.mp h₁).symm.trans (members_iff.mp h₂)
  exact h (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

theorem tile_disjoint {a b : GroupIdx n} (h : a ≠ b) (hn : 100 ∣ n) :
    List.Disjoint (members hn a) (members hn b) := fun _ h1 h2 => member_distinct h h1 h2

theorem members_perm (hn : 100 ∣ n) :
    (Finset.univ.toList.flatMap (members hn)).Perm (Finset.univ : Finset (Torus n)).toList := by
  have h : (Finset.univ.toList.flatMap (members hn)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => members_unique hn i,?_⟩
    exact List.Pairwise.imp (fun {_ _} h => tile_disjoint h hn) (Finset.nodup_toList _)
  refine List.perm_ext_iff_of_nodup h (Finset.nodup_toList _) |>.mpr ?_
  intro x
  obtain ⟨a,ha⟩ := members_cover hn x
  simp only [List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,iff_true]
  exact ⟨a,ha⟩

theorem product_perm {I : Type} {l k : List I} {A : I → Op ι}
    (hc : ∀ i j, Commute (A i) (A j)) (h : l.Perm k) :
    (l.map A).prod = (k.map A).prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap x y l => simp only [List.map_cons,List.prod_cons,← mul_assoc,(hc y x).eq]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem whole_product {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hn : 100 ∣ n) :
    (Finset.univ.toList.map (sourceBlock f hn)).prod = (Finset.univ.toList.map f.patch).prod := by
  have h (i j : Torus n) : Commute (f.patch i) (f.patch j) := by
    by_cases hi : i = j
    · rw [hi]
    exact (supported_prod _ _ _ _ (he.locality i) (he.locality j)).2 (he.separate i j hi)
  apply Eq.trans _ (product_perm h (members_perm hn))
  generalize (Finset.univ : Finset (GroupIdx n)).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons,List.map_append,List.prod_append]
    rfl


end TwoD.B
