import LaneX.Fuel
import LaneX.Slices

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


open Real
set_option maxHeartbeats 700000
variable {u k : ℕ} {a : Axes S} {W : ChartTable d} {E : ℝ → ℝ}

def Indexed (h : ℕ) (W : ChartTable d) := ∀ j ∈ W.sites, j.2 ≤ 80*h

theorem track_total (hh : 0 < h) (hi : Indexed h W) : W.sites.card ≤ 567*h := by
  have hc : tracks.card = 7 := by decide
  have ht : W.sites ⊆ tracks ×ˢ Finset.range (80*h+1) := by
    intro j hj
    have hl : j.1 ∈ tracks := by cases j.1 <;> simp [tracks]
    exact Finset.mem_product.mpr ⟨hl,Finset.mem_range.mpr (Nat.lt_succ_of_le (hi _ hj))⟩
  apply (Finset.card_le_card ht).trans
  rw [Finset.card_product,hc,Finset.card_range]
  omega

theorem base_indexed {D : Alg d} (hw : Organized a h u k E (baseTag h) D W) : Indexed h W := by
  rintro ⟨t,i⟩ hz
  have ht := hw.tag _ hz
  cases t <;> simp [baseTag,base] at ht ⊢ <;> omega

theorem edge_indexed {D : Alg d} {b : Bool} (hw : Organized a h u k E (edgeTag h u k b) D W)
    (hu : u ≤ 66*h) (hk : k ≤ h) : Indexed h W := by
  rintro ⟨t,i⟩ hz
  have ht := hw.tag _ hz
  cases t <;> simp [edgeTag,edge,offset] at ht ⊢ <;> omega

theorem drive_norm (hw : Listed a h u k E W) (hi : Indexed h W)
    (hh : 0 < h) (J : ℝ) (z : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖driveSum W t‖ ≤ reserve E J z h := by
  have hp := hw.pos 1 zero_le_one
  have hi' : (W.sites.card:ℝ) ≤ 567*h := by exact_mod_cast track_total hh hi
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  calc
    _ ≤ ∑ i ∈ W.radii, ((W.sites.card:ℝ)*E 1)*exp (-1*i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hw.price 1
        zero_le_one i hi _ hj t ht).trans_eq ?_)
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ((W.sites.card:ℝ)*E 1)*2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_on _) (by positivity)
    _ ≤ 1200*|E 1| *(h:ℝ)^2 := by
      rw [abs_of_nonneg hp]
      have hm : (W.sites.card:ℝ)*2 ≤ 1200*(h:ℝ)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hm hp]
    _ ≤ _ := by
      unfold reserve fuel
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
        (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem select_control (hw : Listed a h u k E W) (hi : Indexed h W)
    (hh : 0 < h) (p : ℕ → Address → Prop) (J : ℝ) (z : ℕ) :
    Controlled (reserve E J z h) (endFlow (selectTerms W p)) := by
  have hm := select_listed hw p
  have ht : ∀ t ∈ Set.uIcc (0:ℝ) 1, ‖driveSum (selectTerms W p) t‖ ≤ reserve E J z h := by
    rw [Set.uIcc_of_le zero_le_one]
    exact drive_norm hm hi hh J z
  have hp := reserve_nn E J z h
  exact ⟨(end_growth hm).1.unit,by simpa [endFlow] using (flow_norm hp ht).1,
    by simpa [endFlow] using (inverse_norm (drive_cont hm) hp ht).1⟩

structure Ends (a : Axes S) (u k : ℕ) (P : ℝ → ℝ) (C : ℝ) (s : Finset S) (Y : Alg d)
    (l : Bool) : Prop where
  side : Supported d s Y
  collar : Supported d (sideCollar a u k l) Y
  growth : Growth a P Y
  bound : Controlled C Y

theorem ends_of_hat {b : Bool} {s : Finset S} {X Y : Alg d} (hh : 0 < h)
    (hu : u ≤ 66*h) (hk : k ≤ h) (hl : Layout a h u k) (hy : Hat a h u k E b s X Y)
    (J : ℝ) (z : ℕ) :
    ∃ M N, Y = M*N ∧ Ends a u k (growthCost E) (reserve E J z h) s M true ∧
      Ends a u k (growthCost E) (reserve E J z h) s N false := by
  obtain ⟨W,hw,hs,rfl⟩ := hy.shown
  let q := fun lo s (z : Address) => keepHat k z.2 s b z.1 ∧ decide (z.1 = .low) = lo
  have he : ∀ s (z : Address), hatKeep k b s z ↔ q true s z ∨ q false s z := by
    intro s z
    unfold hatKeep q
    cases decide (z.1 = .low) <;> simp
  have hd : ∀ s z, q true s z → ¬q false s z :=
    fun _ _ h₁ h₂ => Bool.noConfusion (h₁.2.symm.trans h₂.2)
  have hg (lo : Bool) : ∀ i ∈ W.radii, ∀ z ∈ W.sites, q lo i z →
      rootBall a h u k z.2 z.1 i ⊆ sideCollar a u k lo := by
    intro i _ z hz hq
    rw [← hq.2]
    exact (hl.collars z.2 i b z.1 (hw.tag z hz) hq.1).1
  have hh' (l : Bool) : Ends a u k (growthCost E) (reserve E J z h) s
      (endFlow (selectTerms W (q l))) l :=
    ⟨within_select hw.list hs _,selected_local hw.list (hg _),
      (end_growth (select_listed hw.list _)).1,
      select_control hw.list (edge_indexed hw hu hk) hh _ J z⟩
  exact ⟨_,_,select_pair hw.list (separated_ends a u k) he hd (hg _) (hg _),hh' _,hh' _⟩

end TwoD.X
