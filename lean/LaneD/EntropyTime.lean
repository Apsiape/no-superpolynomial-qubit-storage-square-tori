import LaneD.Regularize
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β c a v : ℝ} {h : Interaction d} {conv : Convention}
variable {M : Path (Config d)} {P : Propagator (Config d)}
variable {μ : ℝ → Measure (Rotations (energy h))}

def regWeight (S : Type) [Fintype S] := Real.exp (-(Fintype.card S : ℝ))

/-- A regular time in an arbitrary interval, with an arbitrary spectator and input. -/
theorem entropy_time [Nonempty S] [Nonempty κ] (hb : Bounded b β h)
    (he : Averaged conv c β (energy h) M P μ)
    (ha : 0 ≤ a) (hav : a < v)
    (hd : Fintype.card κ ≤ 2 ^ Fintype.card S)
    {X : Op (Config d × κ)} (hx : IsState X) :
    let τ := thermalJoint κ β (energy h)
    ∃ (t : ℝ) (F : Tests d) (A : SuperC (Config d)) (ρ : Op (Config d × κ)),
      t ∈ Ioo a v ∧ Markov (M t) ∧ GibbsStationary β (energy h) (M t) ∧
      TraceDual (M t) A ∧ IsProbabilityMeasure (μ t) ∧
      AveragedFloor conv c β (energy h) F (M t) (μ t) ∧
      ρ.PosDef ∧ trace ρ = 1 ∧ regWeight S • τ ≤ ρ ∧
      Within (2 * regWeight S) ρ (amplify (P t a) X) ∧
      production τ ρ (amplify (M t)) ≤ 2 * (budgetCoeff b * Fintype.card S) / (v-a) := by
  intro τ
  let := config_ne d
  let r := regWeight S
  let Y := mixed r τ X
  let ρ := fun t => amplify (P t a) Y
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hρ (t : ℝ) (ht : a ≤ t) : (ρ t).PosDef ∧ trace (ρ t) = 1 ∧ r • τ ≤ ρ t ∧
      Within (2*r) (ρ t) (amplify (P t a) X) :=
    regularized_state he.evolves he.markov he.stationary (energy_hermitian h) ha ht hx hr hr'
  have hp (t) (ht : t ∈ Icc a v) := (hρ t ht.1).1
  have ht (t) (ht : t ∈ Icc a v) := (hρ t ht.1).2.1
  obtain ⟨hac,hdv⟩ := production_ae he.evolves ha hav.le Y τ hp ht
  have hi := hρ a le_rfl
  have hf := hρ v hav.le
  have hc := volume_cost hb hd hi.1 hi.2.1
  have hl := relEnt_nn hf.1 (thermal_pd (κ := κ) (energy_hermitian h) β)
    (hf.2.1.trans (thermal_state (κ := κ) (energy_hermitian h) β).2.symm)
  have hb' := mul_pos (budgetCoeff_pos b) (show 0 < (Fintype.card S : ℝ) by positivity)
  obtain ⟨F,hF⟩ := he.floor
  let p := fun t => Markov (M t) ∧ GibbsStationary β (energy h) (M t) ∧
    AveragedFloor conv c β (energy h) F (M t) (μ t) ∧ ∃ A, TraceDual (M t) A
  obtain ⟨t,hmt,⟨hm,hs,hfl,A,hA⟩,hprod⟩ :=
    budget_time (p := p) (I := fun t => production τ (ρ t) (amplify (M t)))
      hav hb' hac ((sub_le_self _ hl).trans hc) (by
        filter_upwards [on_interval ha he.markov,on_interval ha he.stationary,
          on_interval ha hF,he.evolves.forward a v ha hav.le,hdv] with t hm hs hfl hA hder
        obtain ⟨A,hA,_⟩ := hA
        exact ⟨⟨hm,hs,hfl,A,hA⟩,hder⟩)
  obtain ⟨hp',ht',hrho,hw⟩ := hρ t hmt.1.le
  exact ⟨t,F,A,ρ t,hmt,hm,hs,hA,he.probability t (ha.trans hmt.1.le),
    hfl,hp',ht',hrho,hw,hprod⟩

end TwoD.D
