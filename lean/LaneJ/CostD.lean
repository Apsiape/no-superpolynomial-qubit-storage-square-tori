import LaneJ.Pretrial
import LaneJ.Place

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
variable {T : Trial d} {m : Auxiliary d} {F G₀ P Z : Alg d}


theorem unitary_norms (h : rotation X) :
    IsUnit X ∧ ‖X‖ ≤ 1 ∧ ‖Xᴴ‖ ≤ 1 := by
  have hu := IsUnit.of_mul_eq_one Xᴴ h.1
  have hn := norm_of_gram X 1 zero_le_one (by rw [h.2,one_pow,one_smul])
  exact ⟨hu,hn,by rwa [Matrix.l2_opNorm_conjTranspose]⟩

theorem near_bound (ha : 0 ≤ A) (hk : 1 ≤ (k:ℝ)) (hf : IsUnit F)
    (hc : SectorCuts G₀ T m) (hs : Lists a h r k T m) (hsu : FourSupport a r F A) :
    twice a r k (4*A) (F⁻¹*T.Unᴴ*F) := by
  have hn : nearPatch a r k ⊆ fourBalls a r (3*k) := by
    intro x hx
    obtain ⟨hm,hu,hv⟩ := Finset.mem_filter.mp hx
    unfold offset at hv
    exact Finset.mem_filter.mpr ⟨hm,by omega,by omega,by omega⟩
  have ht := supported_mono hn hs.near
  have hi : IsUnit T.Unᴴ := IsUnit.of_mul_eq_one T.Un hc.near.2
  have hb : exp (A*((↑(3*k):ℝ)+1)) ≤ exp (4*A*k) := by
    push_cast; rw [exp_le_exp]; nlinarith
  obtain ⟨_,hu,hv⟩ := unitary_norms hc.near
  refine ⟨history_unit hf hi,?_,?_⟩
  · exact (hsu _ _ (sup_star ht)).relax
      ((mul_le_of_le_one_right (exp_pos _).le hv).trans hb)
  · rw [inv_conjugate hf hi,Matrix.inv_eq_left_inv hc.near.1]
    exact (hsu _ _ ht).relax ((mul_le_of_le_one_right (exp_pos _).le hu).trans hb)

def ampCost (A B : ℝ) := 2*growth (rateCost A B)+4*A

theorem late_relative (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B) (hf : IsUnit F)
    (hc : SectorCuts G₀ T m) (hs : Lists a h r k T m) (he : Equations a h r k A B F T m)
    (hsu : FourSupport a r F A) (hr : 60*h < r) :
    twice a r k (ampCost A B) (T.Fr⁻¹ * (T.Unᴴ*T.Fo)) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := hh.large; omega)
  have h₁ := twice_reverse (charge_pair hh ha hb he.clean)
  have h₂ := near_bound ha hk hf hc hs hsu
  have h₃ := charge_pair hh ha hb (he.circle hr)
  have hx := twice_mul (twice_mul h₁ h₂) h₃
  rw [reverse_rel hf hc.fr] at hx
  simp only [mul_assoc] at hx
  rw [← mul_assoc F,inv_right hf,one_mul,← mul_assoc F,inv_right hf,one_mul] at hx
  exact twice_mono hx (by unfold ampCost; linarith)

theorem compare_D (hh : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B) (hf : IsUnit F)
    (hc : SectorCuts G₀ T m) (hs : Lists a h r k T m) (he : Equations a h r k A B F T m)
    (hsu : FourSupport a r F A) (hr : 60*h < r) (hp : Trail d a k i P r) :
    orderWindow (exp (-(2*(ampCost A B*k)))) (exp (2*(ampCost A B*k)))
      (posSquare (before T h r P)) (posSquare (T.Fr*P)) := by
  have hx := late_relative hh ha hb hf hc hs he hsu hr
  have hi := trail_unit hp
  have hz : (T.Fr*P)⁻¹*before T h r P = P⁻¹*(T.Fr⁻¹*(T.Unᴴ*T.Fo))*P := by
    rw [inv_prod hc.fr hi,before,trimmedF,ite_eq_right (not_le.mpr hr)]
    simp only [mul_assoc]
  apply ratio_by_both _ _ (hc.fr.mul hi)
  · rw [hz]; exact expanded_norm (by norm_num) (move_expansion hp hx.2.1)
  · rw [hz,inv_conjugate hi hx.1]
    exact expanded_norm (by norm_num) (move_expansion hp hx.2.2)
  · rw [hz]; exact history_unit hi hx.1

end TwoD.J
