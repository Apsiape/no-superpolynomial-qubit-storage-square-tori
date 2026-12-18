import LaneX.Cup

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

variable {x : Torus L} {s t w : Finset (Torus L)}

theorem off_unit (e : Sites (Torus L)) (w : Finset (Torus L)) (x : Torus L)
    {u : Finset (Slots L)} (hd : Disjoint u (ports w {x})) (i j : Local e x) :
    keep (doubled e) u (wire e w (unitAt e x i j)) =
    if i = j then (e.dim x : ℝ)⁻¹ • (1 : Alg (doubled e)) else 0 := by
  have he (a : Local e x) := keep_cycle (wire_site (single_sup e x i a) w) hd
    (wire e w (unitAt e x a j))
  simp only [← map_mul,unit_mul,ite_true] at he
  by_cases hij : i = j
  · subst j
    have hf : (e.dim x : ℝ) • keep (doubled e) u (wire e w (unitAt e x i i)) = 1 := by
      have hz := congrArg (fun Y => keep (doubled e) u (wire e w Y)) (unit_sum e x)
      simp only [map_sum,map_one,keep_identity] at hz
      rw [← hz]
      have hu (a : Local e x) : keep (doubled e) u (wire e w (unitAt e x a a)) =
          keep (doubled e) u (wire e w (unitAt e x i i)) := (by simpa using (he a).symm)
      simp only [hu,Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
    rw [ite_eq_left rfl,← hf,inv_smul_smul₀ (show (e.dim x:ℝ) ≠ 0 by exact_mod_cast (e.pos x).ne')]
  · simpa [hij,Ne.symm hij] using he i

def bellAtom (e : Sites (Torus L)) (x : Torus L) (i j : Local e x) :=
  hid e (unitAt e x i j) * vis e (unitAt e x i j)

def bell (e : Sites (Torus L)) (x : Torus L) :=
  (e.dim x : ℝ) • ∑ i, ∑ j, bellAtom e x i j

theorem atom_pair (e : Sites (Torus L)) (x : Torus L) (a b i : Local e x) :
    bellAtom e x a i * (bellAtom e x b i)ᴴ = bellAtom e x a b := by
  have he (a : Local e x) : (bellAtom e x a i)ᴴ = bellAtom e x i a := by
    unfold bellAtom vis hid
    rw [conjTranspose_mul,← wire_star,← wire_star,unit_adj]
    exact (vis_hid _ _).eq
  rw [he,bellAtom,bellAtom,mul_assoc,← mul_assoc (vis _ _),(vis_hid _ _).eq]
  simp only [mul_assoc]
  rw [← mul_assoc,← map_mul,← map_mul,unit_mul,ite_eq_left rfl]
  rfl

theorem bell_pos (e : Sites (Torus L)) (x : Torus L) : 0 ≤ bell e x := by
  let i : Local e x := ⟨0,e.pos x⟩
  let R := ∑ a, bellAtom e x a i
  have hr : R*Rᴴ = ∑ a, ∑ b, bellAtom e x a b := by
    simp only [R,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,atom_pair]
    exact Finset.sum_comm
  rw [bell,← hr]
  exact smul_nonneg (Nat.cast_nonneg _) (posSemidef_self_mul_conjTranspose R).nonneg

theorem bell_flat (e : Sites (Torus L)) (x : Torus L) :
    keep (doubled e) (face L) (bell e x) = 1 := by
  have hd : Disjoint (face L) (ports Finset.univ {x}) :=
    (face_rear L).mono_right (chosen_mono (Finset.subset_univ _))
  have he (i j : Local e x) : keep (doubled e) (face L) (bellAtom e x i j) =
      if i = j then (e.dim x:ℝ)⁻¹ • vis e (unitAt e x i j) else 0 := by
    rw [bellAtom,keep_right (vis_sup _)]
    unfold hid
    rw [off_unit _ _ _ hd]
    split <;> simp [smul_mul_assoc]
  simp only [bell,map_smul,map_sum,he,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.smul_sum,← map_sum,unit_sum,map_one,smul_inv_smul₀
    (show (e.dim x:ℝ) ≠ 0 by exact_mod_cast (e.pos x).ne')]

theorem bell_old (e : Sites (Torus L)) (hx : x ∈ w) :
    keep (doubled e) (ports w Finset.univ) (bell e x) = 1 := by
  have hd : Disjoint (ports w Finset.univ) (ports ∅ {x}) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    have he : p.2 = x := Finset.mem_singleton.mp ((port_mem p).mp h₂).1
    have h := ((port_mem p).mp h₁).2.symm.trans ((port_mem p).mp h₂).2
    simp [he,hx] at h
  have he (i j : Local e x) : keep (doubled e) (ports w Finset.univ) (bellAtom e x i j) =
      if i = j then (e.dim x:ℝ)⁻¹ • hid e (unitAt e x i j) else 0 := by
    have hs : Supported (doubled e) (ports w Finset.univ) (hid e (unitAt e x i j)) := by
      rw [← wire_hid (single_sup _ _ _ _) (Finset.singleton_subset_iff.mpr hx)]
      exact wire_univ ..
    rw [bellAtom,keep_left hs]
    unfold vis
    rw [off_unit _ _ _ hd]
    split <;> simp [mul_smul_comm]
  simp only [bell,map_smul,map_sum,he,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Finset.smul_sum,← map_sum,unit_sum,map_one,smul_inv_smul₀
    (show (e.dim x:ℝ) ≠ 0 by exact_mod_cast (e.pos x).ne')]

theorem bell_flip (e : Sites (Torus L)) (x : Torus L) (a b : Local e x) :
    hid e (unitAt e x a b)*bell e x = vis e (unitAt e x b a)*bell e x := by
  have hh (i j : Local e x) : hid e (unitAt e x a b)*bellAtom e x i j =
      if b = i then hid e (unitAt e x a j)*vis e (unitAt e x b j) else 0 := by
    rw [bellAtom,← mul_assoc,← map_mul,unit_mul]
    split
    · next he => rw [he]
    · simp
  have hv (i j : Local e x) : vis e (unitAt e x b a)*bellAtom e x i j =
      if a = i then hid e (unitAt e x a j)*vis e (unitAt e x b j) else 0 := by
    rw [bellAtom,← mul_assoc,(vis_hid _ _).eq,mul_assoc,← map_mul,unit_mul]
    split
    · next he => rw [he]
    · simp
  simp only [bell,mul_smul_comm,Matrix.mul_sum,hh,hv]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j : Local e x =>
    if a = i then hid e (unitAt e x a j)*vis e (unitAt e x b j) else 0)]
  simp

theorem bell_cup (e : Sites (Torus L)) (x : Torus L) : Cup e {x} (bell e x) := by
  refine ⟨bell_pos e x,?_,bell_flat e x,fun w h => bell_old e (Finset.singleton_subset_iff.mp h),?_⟩
  · refine sup_smul _ (supported_sum _ fun i _ => supported_sum _ fun j _ => ?_)
    exact sup_mul (wire_layers (single_sup e x i j) _) (wire_layers (single_sup e x i j) _)
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact bell_flip _ _

theorem cup_exists (e : Sites (Torus L)) (s : Finset (Torus L)) : ∃ P, Cup e s P := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,zero_le_one,sup_one _ _,keep_identity ..,fun _ _ => keep_identity ..,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  | @insert x s hx ih =>
    obtain ⟨P,hp⟩ := ih
    rw [← Finset.singleton_union]
    exact ⟨_,cup_union (bell_cup e x) hp (Finset.disjoint_singleton_left.mpr hx)⟩

end TwoD.X
