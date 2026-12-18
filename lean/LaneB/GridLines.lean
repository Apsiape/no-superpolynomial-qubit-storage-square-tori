import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {a b L n : ℕ}

def splitPoint (n L i : ℕ) := L / n * i + min i (L % n)

theorem split_end (n L : ℕ) (hn : 0 < n) : splitPoint n L n = L := by
  rw [splitPoint,min_eq_right (Nat.mod_lt L hn).le,mul_comm,add_comm,Nat.mod_add_div]

theorem split_range (hn : 0 < n) (ha : a*n ≤ L) (hb : L ≤ b*n)
    (i j : ℕ) (h : i ≤ j) : splitPoint n L i + a*(j-i) ≤ splitPoint n L j ∧
      splitPoint n L j ≤ splitPoint n L i + b*(j-i) := by
  have hq := (Nat.le_div_iff_mul_le hn).mpr ha
  have he := Nat.div_add_mod L n
  rw [mul_comm n] at he
  have hl : L/n ≤ b := by
    by_contra! g
    have h' := Nat.mul_lt_mul_of_pos_right g hn
    omega
  have e : L/n*j = L/n*i + L/n*(j-i) := by rw [← Nat.left_distrib,Nat.add_sub_of_le h]
  rw [splitPoint,splitPoint,e]
  constructor
  · have := Nat.mul_le_mul_right (j-i) hq
    omega
  · rcases hl.eq_or_lt with h'|h'
    · have hz : L%n = 0 := by rw [h'] at he; omega
      rw [hz,h'];simp
    · have h1 := Nat.mul_le_mul_right (j-i) h'
      rw [Nat.succ_mul] at h1
      omega

theorem cycle_scaled {p : Fin n → Fin L}
    (hf : ∀ i j : Fin n, i.val ≤ j.val →
      (p i).val + a*(j.val-i.val) ≤ (p j).val ∧
      (p j).val ≤ (p i).val + b*(j.val-i.val))
    (hg : ∀ i : Fin n, a*i.val ≤ (p i).val ∧ (p i).val ≤ b*i.val ∧
      (p i).val+a*(n-i.val) ≤ L ∧ L ≤ (p i).val+b*(n-i.val))
    (i j : Fin n) (h : i.val ≤ j.val) :
    a * cycleDist i j ≤ cycleDist (p i) (p j) ∧
    cycleDist (p i) (p j) ≤ b * cycleDist i j := by
  have h1 := hf i j h
  have h2 := hg i
  have h3 := hg j
  have eq : n-(j.val-i.val) = n-j.val+i.val := by omega
  have h4 : (p i).val ≤ (p j).val := by omega
  have mm (x y z : ℕ) : x * min y z = min (x*y) (x*z) := by
    rcases le_total y z with h|h
    · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left x h)]
    · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left x h)]
  simp only [cycleDist,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h4,zero_add,
    eq,mm,Nat.left_distrib]
  omega




theorem build_lines {h : ℕ} (hh : 0 < h) (hn : 0 < n)
    (ha : 600*h*n ≤ L) (hb : L ≤ 900*h*n) :
    Nonempty (J.Lines L n h) := by
  let q := splitPoint n L
  have hz : q 0 = 0 := by simp [q,splitPoint]
  have he : q n = L := split_end n L hn
  have step (i j : ℕ) (h : i ≤ j) := split_range hn ha hb i j h
  have pre (i : ℕ) : 600*h*i ≤ q i ∧ q i ≤ 900*h*i := by
    simpa only [show splitPoint n L 0 = 0 from hz,Nat.sub_zero,zero_add] using step 0 i (Nat.zero_le _)
  have last (i : ℕ) (hi : i ≤ n) : q i+600*h*(n-i) ≤ L ∧ L ≤ q i+900*h*(n-i) := by
    simpa only [show splitPoint n L n = L from he] using step i n hi
  have next (i : ℕ) : q i+600*h ≤ q (i+1) ∧ q (i+1) ≤ q i+900*h := by
    simpa using step i (i+1) (by omega)
  have bound (i : Fin n) : q i.val < L := by
    have := (last (i.val+1) i.isLt).1
    have := (next i.val).1
    omega
  let p : Fin n → Fin L := fun i => ⟨_,bound i⟩
  have dist (i j : Fin n) (hij : i.val ≤ j.val) :
      600*h * cycleDist i j ≤ cycleDist (p i) (p j) ∧
      cycleDist (p i) (p j) ≤ 900*h * cycleDist i j :=
    cycle_scaled (p := p) (fun i j => step i.val j.val)
      (fun i => ⟨(pre _).1,(pre _).2,last i.val i.isLt.le⟩) i j hij
  refine ⟨⟨p,fun i => q (i.val+1),?_,?_,?_,?_,fun i => next i.val,?_,?_,?_,?_⟩⟩
  · intro i; exact (Nat.le_add_right _ _).trans (last (i.val+1) i.isLt).1
  · intro i hi; change q i.val = 0; rw [hi,hz]
  · intro i hi; rw [hi,he]
  · intro i j hij; rw [hij]
  · intro i j hij
    simpa only [Nat.sub_sub] using (step (i.val+1) j.val hij).1
  · intro i
    refine ⟨(pre _).1,?_⟩
    rw [Nat.sub_sub,add_comm 1]
    exact (last (i.val+1) i.isLt).1
  · intro i j
    rcases le_total i.val j.val with h|h
    · exact dist i j h
    · simpa only [cycleDist,add_comm] using dist j i h
  · intro x
    have ex : ∃ k : ℕ, x.val < q k := ⟨n,by rw [he]; exact x.isLt⟩
    have hi := Nat.find_spec ex
    have hm : Nat.find ex ≤ n := Nat.find_min' ex (by rw [he]; exact x.isLt)
    have hp : 0 < Nat.find ex := Nat.pos_of_ne_zero (by intro g; rw [g,hz] at hi;omega)
    refine ⟨⟨Nat.find ex - 1,by omega⟩,?_,?_⟩
    · exact le_of_not_gt (Nat.find_min ex (by dsimp [p];omega))
    · change x.val < q (Nat.find ex - 1 + 1)
      rwa [Nat.sub_add_cancel hp]


end TwoD.B
