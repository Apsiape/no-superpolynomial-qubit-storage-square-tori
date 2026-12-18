import LaneJ.Omit
import LaneJ.Expanded
import LaneJ.Ledger

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000

def candidates (r k s : ℕ) :=
  let m := spanAt k s
  (Finset.range (m+1)) ∪ Finset.Icc (r-m) (r+m)

theorem listed (e : Track) : e ∈ tracks := by cases e <;> simp [tracks]

theorem count_dropped (h₀ : RangeOK h r k) (E : Finset Address)
    (he : ∀ z ∈ E, dropped a h r k z.2 s z.1 w) : E.card ≤ 3000000*(k+s+1) := by
  have hc : E ⊆ tracks ×ˢ candidates r k s := by
    intro z hz
    have hm := (root_gaps h₀ (he z hz)).1
    refine Finset.mem_product.mpr ⟨listed _,?_⟩
    rw [candidates]
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Icc]
    unfold offset at hm
    omega
  have ht : tracks.card = 7 := by decide
  have hn : (candidates r k s).card ≤ 3*spanAt k s+2 := by
    unfold candidates
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range,Nat.card_Icc]; omega
  apply (Finset.card_le_card hc).trans
  rw [Finset.card_product,ht]
  unfold spanAt at hn
  omega

theorem drive_positions (h₀ : RangeOK h r k) (hf : CutFlow a h r k w A B X D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ D.radii t) :
    ((D.sites t s).card:ℝ) ≤ 3000000*((k:ℝ)+s+1) := by
  exact_mod_cast count_dropped h₀ _ (hf.omitted t ht s hs)

def directPrice (A B : ℝ) (s : ℕ) := exp A*B*exp (-2000000000*(s:ℝ))

theorem original_radius (hf : CutFlow a h r k w A B X D) (hc : Support a h r k A D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ D.radii t) {z : Address} (hz : z ∈ D.sites t s) :
    Expanded d (rootBall a h r k z.2 z.1) 14 (D.letter t s z) (directPrice A B s) := by
  apply (hc t ht s hs z hz).relax
  apply (mul_le_mul_of_nonneg_left (hf.size t ht s hs z hz) (exp_pos _).le).trans_eq
  rw [directPrice,mul_left_comm,mul_comm (exp A),mul_assoc B,← exp_add,← exp_add,ask]
  congr 2
  ring

theorem exp_geom (I : Finset ℕ) : ∑ s ∈ I, exp (-2*(s:ℝ)) ≤ 2 := by
  have hs : exp (-2) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [add_one_le_exp 2]
  have hh := short_geom (exp_pos _).le hs
  simp_rw [mul_comm (-2:ℝ),exp_nat_mul]
  exact (hh.1.sum_le_tsum I (fun i _ => by positivity)).trans hh.2

def rateCost (A B : ℝ) := 12000000*exp A*B

theorem at_radius (hk : 1 ≤ k) (hb : 0 ≤ B) (i : ℕ) :
    3000000*((k:ℝ)+i+1) * (exp A*B*exp (-3*(i:ℝ))) ≤
      (rateCost A B*k/2)*exp (-2*(i:ℝ)) := by
  have hp : (k:ℝ)+i+1 ≤ 2*k*exp i := by
    have ha : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    nlinarith [add_one_le_exp (i:ℝ), Nat.cast_nonneg (α := ℝ) i]
  calc
    _ ≤ 3000000*(2*k*exp i) * (exp A*B*exp (-3*(i:ℝ))) := by gcongr
    _ = (rateCost A B*k/2) * (exp i*exp (-3*(i:ℝ))) := by unfold rateCost; ring
    _ = _ := by rw [← exp_add,show (i:ℝ)+ -3*i = -2*i by ring]

end TwoD.J
