import LaneB.RimWeight
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}
structure CoastEnds (b : CoastParams) (p : Coast s b.span ⌈b.range⌉₊ h k)
    (q : Config e ≃ (ι × κ)) (P : Op ι) (W : Op (ι × κ)) : Prop where
  unit : IsUnit P
  pd : W.PosDef
  entrance : Supported e p.front (lay q P)
  exit : Supported e p.back (inBasis q W)
  prior : ∀ X : Op (ι × κ), (∀ T : Alg e, Supported e p.left.insideᶜ T →
    Commute (inBasis q X) T) → ‖similarity (liftR κ P) X‖ ≤ (b.weight k)^2 * ‖X‖
  after : ∀ X : Op ι, Supported e p.middle (lay q X) →
    ‖similarity W (liftR κ X)‖ ≤ (b.weight k)^2 * ‖X‖

theorem CoastEnds.clear (h : CoastEnds b p q P W) :
    Commute P (traceRoot W) ∧ Commute (liftR κ P) W :=
  trace_free h.pd h.exit (supported_mono (fun _ hx => Finset.mem_compl.mpr
    (Finset.disjoint_left.mp p.gaps.clear hx)) h.entrance)

theorem CoastEnds.free (h : CoastEnds b p q P W) {X : Op ι}
    (hx : Supported e p.backᶜ (lay q X)) :
    Commute X (traceRoot W) ∧ Commute (liftR κ X) W :=
  trace_free h.pd h.exit hx

theorem CoastEnds.before (g : CoastEnds b p q P W) {X : Op ι}
    (hx : Supported e p.middle (lay q X)) {D : Op (ι × κ)}
    (hd : IsUnit D) (hc : ∀ T : Alg e, Supported e p.left.insideᶜ T → Commute (inBasis q D) T)
    (he : ‖similarity D (liftR κ X)‖ ≤ (b.weight k)^2 * ‖X‖) :
    ‖similarity (D * liftR κ P) (liftR κ X)‖ ≤ (b.weight k)^4 * ‖X‖ := by
  rw [similarity_pair hd (lift_unit g.unit)]
  refine (g.prior _ ?_).trans ?_
  · intro T ht
    rw [basis_sim _ hd,similarity_apply]
    have hu : Commute (lay q X) T :=
      (supported_prod _ _ _ _ (supported_mono Finset.inter_subset_right hx) ht).2 disjoint_compl_right
    exact (((commute_inverse (basis_unit q hd) (hc T ht).symm).symm).mul_left hu).mul_left (hc T ht)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

theorem CoastEnds.prices [Nonempty κ] (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    {X : Op ι} (hx : Supported e p.middle (lay q X)) :
    ‖similarity (traceRoot W) X‖ ≤ (b.weight k)^4 * ‖X‖ ∧
    ‖similarity W (liftR κ X)‖ ≤ (b.weight k)^4 * ‖X‖ ∧
    ‖similarity (W * liftR κ P) (liftR κ X)‖ ≤ (b.weight k)^4 * ‖X‖ ∧
    ‖similarity (liftR κ (traceRoot W) * liftR κ P) (liftR κ X)‖ ≤ (b.weight k)^4 * ‖X‖ := by
  have hW := g.after _ hx
  have hY := sim_trace g.pd hW
  have hy := (trace_root_pd g.pd).isUnit
  have hl : (b.weight k)^2 * ‖X‖ ≤ (b.weight k)^4 * ‖X‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (b.weight_ge _) (by norm_num)) (norm_nonneg _)
  have hf (T : Alg e) (ht : Supported e p.left.insideᶜ T) : Supported e p.backᶜ T :=
    supported_mono (fun x h => Finset.mem_compl.mpr
      (Finset.disjoint_left.mp p.gaps.clear (Finset.mem_union_right _ h))) ht
  refine ⟨hY.trans hl,hW.trans hl,g.before hx g.pd.isUnit ?_ hW,g.before hx (lift_unit hy)
    ?_ ((sim_lift hy _).trans hY)⟩
  · exact fun T ht => (supported_prod _ _ _ _ g.exit (hf T ht)).2 disjoint_compl_right
  · intro T ht
    obtain ⟨Z,rfl⟩ := (hq _).mp (supported_mono (compl_le_compl p.contained) ht)
    exact (lay_comm q).mpr (g.free (hf _ ht)).1.symm

end TwoD.B

