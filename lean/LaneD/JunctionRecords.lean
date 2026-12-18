import LaneD.Routed
import LaneB.Records
import LaneJ.LocalLimit
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

def frameProd (f : TwoD.J.Frame e n) := (Finset.univ.toList.map f.patch).prod

theorem rebase_exterior {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hu : IsUnit f.K)
    (Z : Op (Config e × κ)) :
    amp (Z * liftR κ f.K⁻¹) (liftR κ f.ω) = amp Z (liftR κ (frameProd f)) := by
  have ht : f.ω = amp f.K (frameProd f) := he.weight
  have hc : liftR κ f.K⁻¹ * liftR κ f.K = 1 := by
    rw [← lift_mul,Matrix.nonsing_inv_mul _ (f.K.isUnit_iff_isUnit_det.mp hu),B.lift_one]
  rw [ht,show amp f.K (frameProd f) = f.K * frameProd f * f.Kᴴ from rfl,lift_mul,lift_mul,lift_adj]
  have hz (A B C : Op (Config e × κ)) : amp A (B*C*Bᴴ) = amp (A*B) C := by
    simp only [amp,conjTranspose_mul,mul_assoc]
  rw [hz,mul_assoc Z,hc,mul_one]

theorem exterior_records {W : Alg e} {C ε η : ℝ} (he : Exterior g W f C)
    (hu : IsUnit f.K) (ha : Affordable 10000 ε η) (hη : 0 ≤ η) (ho : Oriented g f ε η)
    (hn : 100 ∣ n) {Z : Op (Config e × κ)} (hz : ∀ i, TwoD.D.Outside (d := e) (vertex g i) Z) :
    ∃ P, Routed g hn (4*(recordK 10000 * ε)) (amp Z (liftR κ (frameProd f))) P := by
  have hs := mul_nonneg (recK_nn 10000) ha.ep
  have hd := B.records he hn ε η ha.ep hη ha.small ha.fine ho
  have hf := B.flags he hn _ hs ha.sector
  have h0 : 0 ≤ 4*(recordK 10000*ε) := mul_nonneg (by norm_num) hs
  have h1 : 4*(recordK 10000*ε) ≤ 1 := by
    have hh := ha.sector
    generalize recordK 10000*ε = y at hh ⊢
    linarith
  choose A hA using fun a => hf a (hd a)
  have hr : Realized g f hn _ A := ⟨⟨_,_,he⟩,h0,h1,hA⟩
  have he' : OnSites (interiors g)ᶜ Z := on_union (fun i => outside_blocks (hz i))
  have hp := record_pairs hr (he'.right (supported_inverse hu he.external))
  rw [rebase_exterior he hu] at hp
  exact ⟨_,hp⟩

def junctionLoss (h : ℕ) := 4*(recordK 10000 * tiny 67 (1/8000) h)

def JunctionReady (h : ℕ) (A B Q q : ℝ) :=
  Prepared h (junctionWidth h) A B (correctionErr Q q (junctionWidth h)) ∧
  Affordable 10000 (tiny 67 (1/8000) h) (assembledError A B Q q h) ∧
  0 ≤ assembledError A B Q q h

theorem junction_ready {A B Q q : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B) (hQ : 0 ≤ Q) (hq : 0 < q) :
    ∀ᶠ h : ℕ in atTop, JunctionReady h A B Q q := by
  filter_upwards [prepared_eventually ha hb hQ hq,
    eventually_afford 10000 (by norm_num : (0:ℝ) ≤ 67) (by norm_num : (0:ℝ) < 1/8000)
      (eta_late A B Q hq)] with h hp ht
  exact ⟨hp,ht,eta_nonnegative hQ h⟩

theorem junction_records {A B H Q q : ℝ} {W : Alg e} {C : ℝ}
    (he : Exterior g W f C) (hu : IsUnit f.K) (hr : JunctionReady h A B Q q)
    (ht : LocalCuts g f (junctionWidth h) A B H (correctionErr Q q (junctionWidth h)))
    {Z : Op (Config e × κ)} (hz : ∀ i, TwoD.D.Outside (d := e) (vertex g i) Z) :
    ∃ P, Routed g (div100 g) (junctionLoss h) (amp Z (liftR κ (frameProd f))) P :=
  exterior_records he hu hr.2.1 hr.2.2 (both_orientations hr.1 ht) _ hz

end TwoD.D
