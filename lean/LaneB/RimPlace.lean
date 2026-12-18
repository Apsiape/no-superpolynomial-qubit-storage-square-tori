import LaneB.RimRecovery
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
theorem insert_lift (X : Op ι) (a : κ) :
    liftR κ X * basisInsert ι a = basisInsert ι a * X := by
  ext ⟨i,b⟩ j
  simp [basisInsert,Matrix.mul_apply,liftR,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,
    mul_ite,Prod.ext_iff,ite_and]

theorem insert_lift_adj (X : Op ι) (a : κ) :
    (basisInsert ι a)ᴴ * liftR κ X = X * (basisInsert ι a)ᴴ := by
  simpa only [conjTranspose_mul,← lift_adj,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (insert_lift Xᴴ a)

theorem reduced_comm {X : Op ι} {C : Op (ι × κ)} (hc : Commute (liftR κ X) C) (a : ℝ)
    (i : κ × κ) : Commute (liftR κ X) (reduced a C i) := by
  unfold reduced scaledFamily discardCols
  apply Commute.smul_right
  rw [← insert_columns]
  show _ * _ = _ * _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc C (liftR κ X),insert_lift,
    Matrix.mul_assoc _ _ (liftR κ X),insert_lift_adj]
  simp only [Matrix.mul_assoc]

theorem smooth_comm {A B X : Op ι} {P : Op (ι × κ)} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h₁ : Commute X A) (h₂ : Commute X B) (hp : Commute (liftR κ X) P) :
    Commute (liftR κ X) (smoothRec A B P) := by
  have hi := loop_integrable ha hb P
  have h (t : ℝ) : Commute (liftR κ X) (lineK 0 t • dressedLoop A B P t) := by
    apply Commute.smul_right
    have hG := commute_boltz h₁ (1/2)
    have hc {D E : Op ι} (hd : Commute X D) (he : Commute X E) :
        Commute X (echoZ D E t) :=
      ((hd.symm.smul_left _).exp_left.symm).mul_right (he.symm.smul_left _).exp_left.symm
    exact (((tack_comm hG).mul_right (tack_comm (hc h₁ h₂))).mul_right hp).mul_right
      ((tack_comm (hc h₂ h₁)).mul_right (tack_comm (commute_inverse (boltz_pd ha _).isUnit hG)))
  change leftM (liftR κ X) (smearAt 0 (fun t => dressedLoop A B P t)) =
    rightM (liftR κ X) (smearAt 0 (fun t => dressedLoop A B P t))
  rw [smearAt,← (leftM _).integral_comp_comm hi,← (rightM _).integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => (h t).eq)

theorem ring_comm [Nonempty κ] (g : CoastEnds b p q P W) {A B X : Op ι}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h₁ : Commute X A) (h₂ : Commute X B) (hx : Supported e p.backᶜ (lay q X)) :
    Commute (liftR κ X) (ringRec A B (traceRoot W) W) := by
  obtain ⟨hy,hw⟩ := g.free hx
  have hg := (boltz_pd hb (1/2)).isUnit
  have hd := (trace_root_pd g.pd)
  have hY := polar_comm hb hd.isHermitian h₂ hy
  have hW : Commute (liftR κ X) (zPolar (liftR κ (boltz (1/2) B)*W)) := by
    rw [lift_boltz,← dressed]
    exact polar_comm (lift_herm hb) g.pd.isHermitian (tack_comm h₂) hw
  have hW' := comm_adjoint_unit (zPolar_unitary ((lift_unit hg).mul g.pd.isUnit)) hW
  exact smooth_comm ha hb h₁ h₂ ((hw.mul_right (hW'.mul_right (tack_comm hY))).mul_right
    (tack_comm (commute_inverse hd.isUnit hy)))

theorem ring_place [Nonempty κ] (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ha' : Supported e p.middle (lay q A)) (hb' : Supported e p.middle (lay q B))
    (a : ℝ) (i : κ × κ) :
    Supported e (ballOn s (5*h)) (inFamily q (reduced a (ringRec A B (traceRoot W) W)) i) := by
  apply support_iff_miss.mpr
  intro x hx c d
  have hs := supported_mono (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx))
    (unit_supported (d := e) x c d)
  have hr := supported_mono (compl_le_compl p.gaps.back_outer) hs
  have hm := supported_mono (compl_le_compl p.gaps.mid_outer) hs
  obtain ⟨X,hX⟩ := (hq _).mp (supported_mono (compl_le_compl Finset.subset_union_right) hr)
  rw [← hX]
  apply Commute.symm
  apply (basis_comm q).mpr
  apply reduced_comm
  apply ring_comm g ha hb
  · exact (lay_comm q).mp (by rw [hX]; exact (supported_prod _ _ _ _ hm ha').2 disjoint_compl_left)
  · exact (lay_comm q).mp (by rw [hX]; exact (supported_prod _ _ _ _ hm hb').2 disjoint_compl_left)
  · rwa [hX]

end TwoD.B

