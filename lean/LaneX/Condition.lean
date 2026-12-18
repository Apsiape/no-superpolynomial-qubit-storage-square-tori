import LaneX.Density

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

variable {u : ℝ}

def flowRate (r J : ℝ) (z : ℕ) := density r J z * kernelCost (1/2) 0

theorem rate_nn (r J : ℝ) (z : ℕ) : 0 ≤ flowRate r J z :=
  mul_nonneg (density_nn _ _ _) (kernelCost_nn _ _)

theorem per_norm (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h)
    (i : Torus n) (u : ℝ) : ‖perGen g F i u‖ ≤ flowRate r J z * h := by
  refine (project_norm _ _).trans ((cut_norm (step_herm g F u)
    (by norm_num : |(1:ℝ)/2| ≤ 1/2) _).trans ?_)
  rw [flowRate,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (root_bound hs hh g i) (kernelCost_nn _ _)

theorem sum_norm (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h)
    (u : ℝ) : ‖summed g F u‖ ≤ flowRate r J z * volume L := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => per_norm hs hh g i u)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (vertices_count g hh) (rate_nn _ _ _)

theorem condition {Y : ℝ → Op ι} (hy : Continuous Y) (hu : u ∈ Set.Icc (0:ℝ) 1)
    {D : ℝ} (hd : 0 ≤ D) (hn : ∀ s, ‖Y s‖ ≤ D) :
    ‖(leftFlow Y u)⁻¹‖ * ‖leftFlow Y u‖ ≤ Real.exp (2*D) := by
  apply (mul_le_mul (inverse_norm hy hd (fun s _ => hn s) (t := u)).1
    (flow_norm (H := Y) hd (fun s _ => hn s)).1 (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp,abs_of_nonneg hu.1]
  linarith [mul_le_of_le_one_right hd hu.2]

theorem per_condition (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : 2*flowRate r J z ≤ A) (i : Torus n) :
    ‖(leftFlow (perGen g F i) u)⁻¹‖ * ‖leftFlow (perGen g F i) u‖ ≤ Real.exp (A*h) := by
  have := rate_nn r J z
  refine (condition (per_cont g F i) hu (by positivity : 0 ≤ flowRate r J z*h)
    (per_norm hs hh g i)).trans ?_
  rw [← mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (by positivity))

theorem sum_condition (hs : Sheet d₀ r J z F) (hh : 0 < h) (g : Mesh L n h)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ha : 2*flowRate r J z ≤ A) :
    ‖(leftFlow (summed g F) u)⁻¹‖ * ‖leftFlow (summed g F) u‖ ≤ Real.exp (A*volume L) := by
  have := rate_nn r J z
  have hn : 0 ≤ volume L := by unfold volume; positivity
  refine (condition (summed_cont g F) hu (by positivity : 0 ≤ flowRate r J z*volume L)
    (sum_norm hs hh g)).trans ?_
  rw [← mul_assoc]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hn)

def otherCount (i : Torus n) := Fintype.card {j : Torus n // j ≠ i}
def others (i : Torus n) (j : Fin (otherCount i)) :=
  ((Fintype.equivFin {j : Torus n // j ≠ i}).symm j).val

theorem others_ne (i : Torus n) (j : Fin (otherCount i)) : others i j ≠ i :=
  ((Fintype.equivFin {j : Torus n // j ≠ i}).symm j).property

theorem others_inj (i : Torus n) : Function.Injective (others i) :=
  fun _ _ he => (Fintype.equivFin {j : Torus n // j ≠ i}).symm.injective (Subtype.ext he)

theorem others_count (i : Torus n) : otherCount i ≤ Fintype.card (Torus n) :=
  Fintype.card_le_of_injective (fun j : {j : Torus n // j ≠ i} => j.val) Subtype.val_injective

theorem others_perm (i : Torus n) :
    Finset.univ.toList.Perm (i :: (Finset.univ.toList.map (others i))) := by
  have hi : i ∉ Finset.univ.toList.map (others i) := by
    intro ht
    obtain ⟨j,_,hj⟩ := List.mem_map.mp ht
    exact others_ne i j hj
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.nodup_cons.mpr ⟨hi,(Finset.nodup_toList _).map (others_inj i)⟩)).mpr ?_
  intro j
  rw [Finset.mem_toList,List.mem_cons,List.mem_map]
  refine iff_of_true (Finset.mem_univ _) ?_
  by_cases he : j = i
  · exact Or.inl he
  let a : {j : Torus n // j ≠ i} := ⟨j,he⟩
  let b := Fintype.equivFin {j : Torus n // j ≠ i}
  exact Or.inr ⟨b a,Finset.mem_toList.mpr (Finset.mem_univ _),
    congrArg Subtype.val (b.symm_apply_apply a)⟩

theorem peel_word (hh : 0 < h) (g : Mesh L n h) {Y : Torus n → Alg e}
    (hy : ∀ j, Supported e (blockAt g j) (Y j)) (i : Torus n) :
    word Y = word (fun j => Y (others i j)) * Y i := by
  have hc (a b : Torus n) : Commute (Y a) (Y b) := by
    by_cases he : a = b
    · rw [he]
    exact (supported_prod _ _ _ _ (hy a) (hy b)).2 (block_sep hh g a b he)
  have hs := product_perm hc (others_perm i)
  rw [List.map_cons,List.prod_cons,List.map_map] at hs
  apply hs.trans
  apply Commute.list_prod_right
  intro X hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact hc i _

end TwoD.X
