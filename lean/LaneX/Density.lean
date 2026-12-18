import LaneX.Restore

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 800000

def side (o x : Torus L) := min (cycleDist o.1 x.1) (cycleDist o.2 x.2)

def octant (o x : Torus L) :=
  (decide (cycleDist o.1 x.1 ≤ cycleDist o.2 x.2),quadrant o x)

def encode (o x : Torus L) := (octant o x,torusDist o x,side o x)

theorem arc_unique {o x y : Fin L} (he : cycleDist o x = cycleDist o y)
    (hs : decide (forward o x ≤ forward x o) = decide (forward o y ≤ forward y o)) :
    x = y := by
  apply forward_inj o
  have hx := forward_dist o x
  have hy := forward_dist o y
  simp only [decide_eq_decide] at hs
  unfold forward at hs hx hy ⊢
  split_ifs at * <;> omega

theorem encode_inj (o : Torus L) : Function.Injective (encode o) := by
  intro x y he
  simp only [encode,octant,Prod.mk.injEq,quadrant,torusDist,side] at he
  obtain ⟨⟨hv,hx,hy⟩,hr,hd⟩ := he
  simp only [decide_eq_decide] at hv
  exact Prod.ext (arc_unique (by omega) hx) (arc_unique (by omega) hy)

theorem polar_count {s : Finset (Torus L)} {R T : Finset ℕ} {o : Torus L}
    (hs : ∀ x ∈ s, torusDist o x ∈ R ∧ side o x ∈ T) :
    s.card ≤ 8 * R.card * T.card := by
  have hi : s.image (encode o) ⊆ Finset.univ ×ˢ (R ×ˢ T) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr (hs x hx)⟩
  rw [← Finset.card_image_of_injective _ (encode_inj o)]
  apply (Finset.card_le_card hi).trans
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem patch_in {x : Torus L} {u : ℕ} {i : Torus n}
    (hx : torusDist (corner g i) x < u) : x ∈ patchAt g i u := by
  have ha {a b : Fin L} (h : cycleDist a b < u) : axisPatch a u b := by
    rw [(forward_dist a b).2] at h
    unfold axisPatch
    unfold forward at h ⊢
    split_ifs at * <;> omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha (lt_of_le_of_lt (le_max_left ..) hx),
    ha (lt_of_le_of_lt (le_max_right ..) hx)⟩

theorem touches_bound (hs : Sheet d₀ r J z F) {a : Finset (Fin F.count)}
    {s : Finset (Torus L)} (ha : ∀ j ∈ a, meets s (F.supp j)) :
    a.card ≤ s.card*z := by
  apply (Finset.card_le_card (t := touching F s) ?_).trans
  · exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ => (hs.1 x).2
  · intro j hj
    obtain ⟨x,hx,hx'⟩ := ha j hj
    exact Finset.mem_biUnion.mpr ⟨x,hx',Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

theorem perimeter_count (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    (Finset.univ.filter (fun j => crosses (vertex g i) (F.supp j))).card ≤
      (8*(⌈r⌉₊+1)*81*z)*h := by
  let o := corner g i
  let s := (vertex g i).filter fun x => 80*h ≤ torusDist o x + ⌈r⌉₊
  have hb : s.card ≤ 8*(⌈r⌉₊+1)*(81*h) := by
    apply (polar_count (s := s) (o := o) (R := Finset.Icc (80*h-⌈r⌉₊) (80*h))
      (T := Finset.range (81*h)) ?_).trans
    · rw [Nat.card_Icc,Finset.card_range]
      gcongr; omega
    · intro x hx
      obtain ⟨hx,hle⟩ := Finset.mem_filter.mp hx
      have h₁ : torusDist o x ≤ 80*h := vertex_dist hx
      rw [Finset.mem_Icc,Finset.mem_range]
      have h₂ : side o x ≤ torusDist o x := (min_le_left ..).trans (le_max_left ..)
      omega
  refine (touches_bound hs (s := s) ?_).trans ((Nat.mul_le_mul_right z hb).trans_eq (by ring))
  intro j hj
  obtain ⟨⟨x,hx,hx'⟩,hne⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hne
  have h₁ : 80*h ≤ torusDist o y := le_of_not_gt fun ht => hy' (patch_in ht)
  exact ⟨x,hx,Finset.mem_filter.mpr ⟨hx',h₁.trans ((TwoD.B.torus_triangle o x y).trans
    (Nat.add_le_add_left (sheet_dist hs hx hy) _))⟩⟩

def density (r J : ℝ) (z : ℕ) := ((8*(⌈r⌉₊+1)*81*z:ℕ) : ℝ) * |J|

theorem density_nn (r J : ℝ) (z : ℕ) : 0 ≤ density r J z := by unfold density; positivity

theorem part_bound (hs : Sheet d₀ r J z F) (p : Fin F.count → Prop) :
    ‖part F p‖ ≤ ((Finset.univ.filter p).card : ℝ) * |J| := by
  rw [part_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => |J|)
    (fun j _ => (hs.2 j).1.trans (le_abs_self J))).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem root_bound (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h) (i : Torus n) :
    ‖root g F i‖ ≤ density r J z * h := by
  rw [root,norm_neg,wall]
  apply (part_bound hs _).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (perimeter_count hs hh g i)) (abs_nonneg J)).trans_eq
  rw [Nat.cast_mul,density,mul_right_comm]

theorem card_volume (s : Finset (Torus L)) : (s.card : ℝ) ≤ volume L := by
  unfold volume
  apply Nat.cast_le.mpr
  simpa [Torus,pow_two] using Finset.card_le_univ s

theorem wall_bound (hs : Sheet d₀ r J z F) (s : Finset (Torus L)) :
    ‖wall F s‖ ≤ (z*|J|)*volume L := by
  unfold wall
  apply (part_bound hs _).trans
  have h₁ := touches_bound hs (a := Finset.univ.filter (fun j => crosses s (F.supp j)))
    (s := s) (fun j hj => (Finset.mem_filter.mp hj).2.1)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (abs_nonneg J)).trans
  rw [Nat.cast_mul,mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (card_volume s) (by positivity)

theorem length_le (g : Mesh L n h) : n*h ≤ L := by
  let i : Fin n := ⟨0,g.count⟩
  have h₁ := g.hor.len i
  have h₂ := (g.hor.margin i).2
  have he : n-1-i.val+1 = n := by dsimp [i]; have := g.count; omega
  have h₃ : 600*h*n ≤ L := by
    rw [← he,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right n (show h ≤ 600*h by omega)).trans h₃

theorem vertices_count (g : Mesh L n h) (hh : 0 < h) :
    (Fintype.card (Torus n):ℝ) * h ≤ volume L := by
  have h₁ := length_le g
  have h₂ : n ≤ L := (Nat.le_mul_of_pos_right n hh).trans h₁
  unfold volume
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  simp only [Torus,Fintype.card_prod,Fintype.card_fin,pow_two,mul_assoc]
  exact Nat.mul_le_mul h₂ h₁

theorem nodes_le (g : Mesh L n h) (hh : 0 < h) :
    (Fintype.card (Torus n):ℝ) ≤ volume L :=
  (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ h by exact_mod_cast hh)).trans
    (vertices_count g hh)

end TwoD.X
