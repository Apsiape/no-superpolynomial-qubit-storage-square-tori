import LaneB.Distance
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {L : ℕ}

def rowNo (x y : Torus L) := forward x.1 y.1

def colNo (x y : Torus L) := forward x.2 y.2

def place (x y : Torus L) := rowNo x y * L + colNo x y

theorem forward_mod (a b : Fin L) : (b.val + L - a.val) % L = forward a b := by
  rw [forward]
  split
  · rw [show b.val + L - a.val = b.val - a.val + L by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem in_sq {x y : Torus L} {s : ℕ} :
    y ∈ sq x s ↔ rowNo x y < s ∧ colNo x y < s := by
  simp [sq,rowNo,colNo,forward_mod]

theorem place_lt {x y z : Torus L} (h : rowNo x y < rowNo x z) :
    place x y < place x z := by
  have h1 : colNo x y < L := (forward_dist _ _).1
  have h2 := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at h2
  unfold place
  omega

theorem place_inj (x : Torus L) : Function.Injective (place x) := by
  intro y z h
  have e : rowNo x y = rowNo x z := le_antisymm
    (le_of_not_gt fun g => (place_lt g).ne h.symm)
    (le_of_not_gt fun g => (place_lt g).ne h)
  rw [place,place,e] at h
  exact Prod.ext (forward_inj _ e) (forward_inj _ (Nat.add_left_cancel h))

theorem forward_near {a b c : Fin L} {R : ℕ} (h : cycleDist b c ≤ R)
    (hl : R ≤ forward a b) (hr : forward a b + R < L) :
    forward a c ≤ forward a b + R ∧ forward a b ≤ forward a c + R := by
  simp only [cycleDist] at h
  unfold forward at *
  split_ifs at * <;> omega

def Initial (x : Torus L) (s : ℕ) (t : Finset (Torus L)) :=
  t ⊆ sq x s ∧ ∀ y ∈ t, ∀ z ∈ sq x s, place x z < place x y → z ∈ t

def edgeSites (t : Finset (Torus L)) (R : ℕ) :=
  t.filter fun y => ∃ z ∉ t, torusDist y z ≤ R

theorem edges_in_strips {x : Torus L} {s R : ℕ} {t : Finset (Torus L)}
    (ht : Initial x s t) (hs : s ≤ L) {u : Torus L} (hu : u ∈ t)
    (_hm : ∀ z ∈ t, place x z ≤ place x u) {y : Torus L} (hy : y ∈ edgeSites t R) :
    (rowNo x y < R ∨ rowNo x u ≤ rowNo x y + R) ∨
    (colNo x y < R ∨ s ≤ colNo x y + R) := by
  obtain ⟨_,z,hz,h⟩ := Finset.mem_filter.mp hy
  have hux := (in_sq.mp (ht.1 hu)).1
  by_contra! hne
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hne
  have h5 := (forward_near (a := x.1) (le_trans (le_max_left _ _) h) h1
    (h2.trans_le (hux.le.trans hs))).1
  have h6 := (forward_near (a := x.2) (le_trans (le_max_right _ _) h) h3
    (h4.trans_le hs)).1
  have h7 : rowNo x z < rowNo x u := h5.trans_lt h2
  exact hz (ht.2 u hu z (in_sq.mpr ⟨h7.trans hux,h6.trans_lt h4⟩) (place_lt h7))

def ends (k R : ℕ) := Finset.range R ∪ Finset.Icc (k-R) k

theorem ends_card (k R : ℕ) : (ends k R).card ≤ 2*(R+1) := by
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_range,Nat.card_Icc]
  omega

theorem edges_card {x : Torus L} {s : ℕ} {t : Finset (Torus L)}
    (ht : Initial x s t) (hs : s ≤ L) (R : ℕ) :
    (edgeSites t R).card ≤ 4*(R+1)*s := by
  rcases t.eq_empty_or_nonempty with e|hne
  · simp [edgeSites,e]
  obtain ⟨u,hu,hm⟩ := t.exists_max_image (place x) hne
  let f (y : Torus L) := (rowNo x y,colNo x y)
  have hi : Function.Injective f := fun _ _ h =>
    Prod.ext (forward_inj _ (congrArg Prod.fst h)) (forward_inj _ (congrArg Prod.snd h))
  let a := ends (rowNo x u) R ×ˢ Finset.range s
  let b := Finset.range s ×ˢ ends s R
  have g : (edgeSites t R).image f ⊆ a ∪ b := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hp
    have hy' := (Finset.mem_filter.mp hy).1
    have hr := le_of_not_gt (fun h => (hm y hy').not_gt (place_lt h))
    obtain ⟨h1,h2⟩ := in_sq.mp (ht.1 hy')
    have hg := edges_in_strips ht hs hu hm hy
    simp only [a,b,Finset.mem_union,Finset.mem_product,ends,Finset.mem_range,Finset.mem_Icc,f]
    omega
  rw [← Finset.card_image_of_injective _ hi]
  apply (Finset.card_le_card g).trans
  apply (Finset.card_union_le _ _).trans
  simp only [a,b,Finset.card_product,Finset.card_range]
  have h := Nat.mul_le_mul_right s (ends_card (rowNo x u) R)
  have k := Nat.mul_le_mul_left s (ends_card s R)
  apply (add_le_add h k).trans
  exact le_of_eq (by ring)


end TwoD.B
