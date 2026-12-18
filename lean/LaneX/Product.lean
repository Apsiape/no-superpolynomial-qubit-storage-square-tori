import LaneX.Walls
import LaneB.FrameProduct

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

theorem half_local {s : Finset S} {X : Alg d} (hx : Supported d s X) :
    Supported d s (boltz (1/2) X) :=
  support_iff_miss.mpr fun x hi a b =>
    ((support_iff_miss.mp hx x hi a b).smul_left (-(1/2:ℝ))).exp_left

theorem half_sum {X Y : Op ι} (h : Commute X Y) :
    boltz (1/2) (X+Y) = boltz (1/2) X * boltz (1/2) Y := by
  unfold boltz
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

theorem left_unique {H f : ℝ → Op ι} (hc : Continuous H) (h0 : f 0 = 1)
    (hd : ∀ t, HasDerivAt f (H t * f t) t) (t : ℝ) : leftFlow H t = f t := by
  have he (s) : HasDerivAt (fun u => rightFlow (-H) u * f u) 0 s := by
    convert! (right_deriv hc.neg s).mul (hd s) using 1
    simp [mul_assoc]
  have hf := at_zero_of_const he t
  rw [right_zero,h0,one_mul] at hf
  calc
    leftFlow H t = leftFlow H t * (rightFlow (-H) t * f t) := by rw [hf,mul_one]
    _ = _ := by rw [← mul_assoc,mul_eq_one_comm.mp (inverse_flow hc t),one_mul]

theorem left_add {H Y : ℝ → Op ι} (hh : Continuous H) (hy : Continuous Y)
    (hc : ∀ s u, Commute (H s) (Y u)) (t : ℝ) :
    leftFlow (fun s => H s + Y s) t = leftFlow H t * leftFlow Y t := by
  refine left_unique (f := fun s => leftFlow H s * leftFlow Y s)
    (hh.add hy) (by simp [left_zero]) ?_ t
  intro s
  have hu := left_commute hh (fun u => hc u s) s
  convert! (left_deriv hh s).mul (left_deriv hy s) using 1
  simp only [Pi.add_apply,add_mul,mul_assoc]
  rw [← mul_assoc (leftFlow H s) (Y s),hu.eq,mul_assoc]

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → Finset S}
variable {D E : I → Alg d} {u : I → ℝ → Alg d}

def word (D : I → Op ι) := (Finset.univ.toList.map D).prod

theorem word_local (hw : ∀ i, Supported d (w i) (D i)) :
    Supported d (Finset.univ.biUnion w) (word D) := by
  apply supported_mono _ (word_support Finset.univ.toList (w := w) (U := D) (fun i _ => hw i))
  intro x hx
  obtain ⟨i,_,hi⟩ := (mem_footprint _ _ _).mp hx
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem word_zip (hs : ∀ i j, i ≠ j → Commute (D i) (E j)) :
    word D * word E = word (fun i => D i * E i) := by
  suffices ∀ l : List I, l.Nodup →
      (l.map D).prod * (l.map E).prod = (l.map fun i => D i * E i).prod from
    this _ (Finset.nodup_toList _)
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc : Commute (l.map D).prod (E i) := by
      apply Commute.list_prod_left
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact hs j i (fun h => hi (h ▸ hj))
    simp only [List.map_cons,List.prod_cons,← ih hl,mul_assoc,← mul_assoc (l.map D).prod (E i),hc.eq]

theorem word_unitary {D : I → Op ι} (hu : ∀ i, D i ∈ Matrix.unitaryGroup ι ℂ) :
    word D ∈ Matrix.unitaryGroup ι ℂ := by
  suffices ∀ l : List I, (l.map D).prod ∈ Matrix.unitaryGroup ι ℂ from this _
  intro l
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons i l ih => exact Submonoid.mul_mem _ (hu i) ih

theorem sum_local (hw : ∀ i, Supported d (w i) (D i)) :
    Supported d (Finset.univ.biUnion w) (∑ i, D i) :=
  supported_sum _ fun i _ => supported_mono (Finset.subset_biUnion_of_mem w (Finset.mem_univ i)) (hw i)

theorem commute_sum {a : I → Op ι} {l : Finset I} {X : Op ι}
    (hh : ∀ j ∈ l, Commute X (a j)) : Commute X (∑ j ∈ l, a j) := by
  unfold Commute SemiconjBy
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j hj => (hh j hj).eq

theorem word_half (hw : ∀ i, Supported d (w i) (D i))
    (hd : ∀ i j, i ≠ j → Disjoint (w i) (w j)) :
    boltz (1/2) (∑ i, D i) = word (fun i => boltz (1/2) (D i)) := by
  suffices ∀ l : List I, l.Nodup →
      boltz (1/2) (∑ i ∈ l.toFinset, D i) = (l.map fun i => boltz (1/2) (D i)).prod by
    simpa only [word,Finset.toList_toFinset] using! this _ (Finset.nodup_toList (Finset.univ : Finset I))
  intro l hl
  induction l with
  | nil => simp [boltz_zero]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc : Commute (D i) (∑ j ∈ l.toFinset, D j) := by
      apply commute_sum
      intro j hj
      exact (supported_prod _ _ _ _ (hw i) (hw j)).2
        (hd i j fun e => hi (e.symm ▸ List.mem_toFinset.mp hj))
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),half_sum hc,ih hl]
    rfl

theorem word_flow (hu : ∀ i, Continuous (u i)) (hw : ∀ i t, Supported d (w i) (u i t))
    (hd : ∀ i j, i ≠ j → Disjoint (w i) (w j)) (t : ℝ) :
    leftFlow (fun s => ∑ i, u i s) t = word (fun i => leftFlow (u i) t) := by
  suffices ∀ l : List I, l.Nodup →
      leftFlow (fun s => ∑ i ∈ l.toFinset, u i s) t = (l.map fun i => leftFlow (u i) t).prod by
    simpa only [word,Finset.toList_toFinset] using! this _ (Finset.nodup_toList (Finset.univ : Finset I))
  intro l hl
  induction l with
  | nil =>
    simp only [List.toFinset_nil,Finset.sum_empty,List.map_nil,List.prod_nil]
    exact left_unique (f := fun _ => 1) continuous_const rfl
      (fun s => by simpa using hasDerivAt_const s (1 : Alg d)) t
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hc (a b : ℝ) : Commute (u i a) (∑ j ∈ l.toFinset, u j b) := by
      apply commute_sum
      intro j hj
      exact (supported_prod _ _ _ _ (hw i a) (hw j b)).2
        (hd i j fun e => hi (e.symm ▸ List.mem_toFinset.mp hj))
    have ht : Continuous (fun s => ∑ j ∈ l.toFinset, u j s) := continuous_finsetSum _ (fun j _ => hu j)
    simp only [List.toFinset_cons,Finset.sum_insert (show i ∉ l.toFinset by simpa using hi),
      left_add (hu i) ht hc,ih hl,List.map_cons,List.prod_cons]

end TwoD.X
