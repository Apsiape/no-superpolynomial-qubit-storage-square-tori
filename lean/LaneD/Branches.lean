import LaneD.LogWidth
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
open TwoD.J (width width_top)

theorem uniform_branches (d₀ : ℕ) (r J : ℝ) (z : ℕ) (hβ : 0 < β) :
    ∃ p : ℝ, 0 < p ∧ ∀ (conv : Convention) (c : ℝ), 0 < c →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 1 ≤ N₀ ∧ ∀ L : ℕ, N₀ ≤ L^2 →
      ∀ T : ℝ, ((L^2 : ℕ) : ℝ) ^ p ≤ T →
      ∀ (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
      ∀ M P μ, Averaged conv c β (energy F) M P μ →
      Branches (L^2) P T (C * volume L ^ (-9 : ℝ)) := by
  let B := boxBounds 2 d₀ r J z β
  obtain ⟨R,γ,k,hR,hγ,hspl⟩ := uniform_split B d₀ r J z hβ
  let D := 80000 + 10/γ
  have hd : 0 < D := by unfold D; positivity
  have hD : 80000 ≤ D := le_add_of_nonneg_right (by positivity)
  have hd' : 10 ≤ γ*D := by
    unfold D
    rw [mul_add,mul_div_cancel₀ _ hγ.ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨p,hp,ht⟩ := interval_patches B hβ (by positivity : 0 < 2*D+1) hR
    (by norm_num : (0:ℝ) < 6) r
  refine ⟨p,hp,fun conv c hc => ?_⟩
  let C := splitConstant d₀ r J z β
  have hC : 0 < C := split_pos ..
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp (((ht conv c hc).and
    (tendsto_natCast_atTop_atTop.eventually ((width_top hd).eventually hspl))).and
    ((width_room (k := k) hd).and (tendsto_natCast_atTop_atTop.eventually (width_range hD))))
  refine ⟨C+2,max N₀ 1,by positivity,le_max_right ..,?_⟩
  intro L hL T hT e F hs M P μ hav a v ha hv
  obtain ⟨⟨ht,hg⟩,hl,hn,hw,hx,hu,he⟩ := hN (L^2) ((le_max_left ..).trans hL)
  have hb : Bounded B β F := sheet_bounded hβ hs
  apply branch_interval (ht rfl hs hb hav hw hx hu hT ha hv) hs hb hg (hl rfl) hx
  rw [regWeight,torus_size,add_mul]
  exact add_le_add (split_rate d₀ r J z β hD hγ hd' hn) (mul_le_mul_of_nonneg_left he (by norm_num))

end TwoD.D
