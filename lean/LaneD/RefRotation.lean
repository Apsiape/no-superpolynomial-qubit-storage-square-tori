import LaneD.BroadTwirl
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

variable {w R α y : ℝ} {B : Bounds} {ρ : Op (Config e × τ)}

def wideU (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ := ⟨_,lift_unitary U.property⟩

theorem wide_rotate (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup ι ℂ) (X : Op ι) :
    rotate (star (wideU κ U)) (liftR κ X) = liftR κ (rotate (star U) X) := by
  rw [rotate,rotate,Unitary.conjStarAlgAut_star_apply,Unitary.conjStarAlgAut_star_apply]
  simp only [Unitary.coe_star,star_eq_conjTranspose,lift_mul,lift_adj]
  rfl

variable {U : Matrix.unitaryGroup (Config e) ℂ} {δ : ℝ}

theorem rotated_entry (hu : rotatingTests U h δ) (hx : HC ρ) {x : Torus L}
    (hs : OnSites (ballOn {x} h)ᶜ ρ) (a b : Local e x) :
    ‖bracket (liftR τ (unitAt e x a b)) (rotate (wideU τ U) ρ)‖ ≤ 2 * δ := by
  obtain ⟨T,ht,he⟩ := hu x a b
  have hg : Commute (liftR τ T) ρ := by
    change _ * _ = _ * _
    apply block_ext
    intro i j
    rw [liftR,block_left,block_right]
    exact ((supported_prod _ _ _ _ ht (hs i j)).2 disjoint_compl_right).eq
  let Z := rotate (star (wideU τ U)) (liftR τ (unitAt e x a b))
  have hz : ‖Z-liftR τ T‖ ≤ δ := by
    rw [show Z = _ from wide_rotate τ U (unitAt e x a b),← lift_sub]
    exact (lift_norm _).trans he
  have hh : bracket (Z-liftR τ T) ρ = bracket Z ρ := by
    rw [bracket,bracket,sub_mul,mul_sub,hg.eq]
    abel
  have hr := bracket_norm (Z-liftR τ T) ρ
  rw [hh,← rotate_norm (wideU τ U) (bracket _ _),bracket,map_sub,map_mul,map_mul,
    show rotate (wideU τ U) Z = _ from unrotate_left _ (liftR τ (unitAt e x a b))] at hr
  exact hr.trans ((mul_le_of_le_one_right (by positivity) hx.2).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num)))

theorem rotated_fill (hu : rotatingTests U h δ) (hx : HC ρ)
    (hs : ∀ x ∈ s, OnSites (ballOn {x} h)ᶜ ρ)
    (hd : ∀ x, e.dim x ≤ d₀) (hδ : 0 ≤ δ) :
    let T := rotate (wideU τ U) ρ
    ‖T - amplify (averageOut s) T‖ ≤ TwoD.J.volume L * ((d₀:ℝ)^2 * (2*δ)) := by
  intro T
  have hc : s.card ≤ L^2 := by simpa [Torus,pow_two] using Finset.card_le_univ s
  refine (broad_distance s T (δ := (d₀:ℝ)^2 * (2*δ)) (fun x hx' => ?_)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  exact (twirl_lip x T (rotated_entry hu hx (hs x hx'))).trans (by gcongr;exact hd _)

end TwoD.D
