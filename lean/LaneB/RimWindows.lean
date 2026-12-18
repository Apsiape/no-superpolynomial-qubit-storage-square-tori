import LaneB.CoastEnds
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
theorem loc_window {w : Finset (Torus L)} {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Supported e p.middle (lay q A)) (hd : Supported e p.middle (lay q B))
    (hw : w ⊆ p.middle) (hl : LocEcho q A B w b k)
    {D : Op τ} (hu : IsUnit D) (π : Op ι →L[ℂ] Op τ) (hn : ∀ X, ‖π X‖ ≤ ‖X‖)
    (ht : ∀ X, Supported e p.middle (lay q X) →
      ‖similarity D (π X)‖ ≤ (b.weight k)^4*‖X‖)
    (hf : ∀ X, Supported e w (lay q X) → Commute (π X) D) :
    EchoWindow A B π D (b.err k) (b.time k) b.long := by
  constructor
  · intro t h
    obtain ⟨U,_,hs,he⟩ := hl t h
    have hx : Supported e p.middle (lay q (echo A B t)) := by
      rw [lay_echo,echo]
      exact support_pair (supported_wave hc _) (supported_wave hd _)
    have hr : Supported e p.middle (lay q (echo A B t - U)) := by
      rw [lay,lift_sub]
      exact supported_sub hx (supported_mono hw hs)
    have h₁ : distortion D (π (echo A B t)) = distortion D (π (echo A B t-U)) := by
      rw [map_sub,map_sub,distortion_apply D (π U),similarity_fixed hu (hf U hs),sub_self,sub_zero]
    rw [h₁,distortion_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (ht _ hr) (hn _)).trans ?_)
    rw [← add_one_mul]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b.local_pays k).2 (abs_nonneg _)
  intro t h
  have hx : Supported e p.middle (lay q (echo A B t)) := by
    rw [lay_echo,echo]
    exact support_pair (supported_wave hc _) (supported_wave hd _)
  exact (ht _ hx).trans ((mul_le_of_le_one_right (by positivity)
    (unitary_bound (echo_unitary ha hb t))).trans (b.far h))

variable [Nonempty κ] {A B : Op ι}

theorem CoastEnds.outer_windows (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Supported e p.middle (lay q A)) (hd : Supported e p.middle (lay q B))
    (hl : LocEcho q A B p.first.belt b k) :
    EchoWindow A B (liftC κ) (W * liftR κ P) (b.err k) (b.time k) b.long ∧
    EchoWindow B A (liftC κ) (liftR κ (traceRoot W) * liftR κ P) (b.err k) (b.time k) b.long := by
  have hx : p.first.belt ⊆ p.backᶜ := calc
    _ ⊆ p.second.insideᶜ := p.gaps.far_second
    _ ⊆ _ := compl_le_compl p.gaps.back_second
  have hp (X : Op ι) (hs : Supported e p.first.belt (lay q X)) : Commute X P :=
    (lay_comm q).mp ((supported_prod _ _ _ _ (supported_mono p.gaps.far_front hs)
      g.entrance).2 disjoint_compl_left)
  exact ⟨loc_window (p := p) ha hb hc hd p.gaps.first_mid hl (g.pd.isUnit.mul (lift_unit g.unit))
    (liftC κ) lift_norm (fun _ h => (g.prices hq h).2.2.1) (fun X h =>
      (g.free (supported_mono hx h)).2.mul_right (tack_comm (hp X h))),
    loc_window (p := p) hb ha hd hc p.gaps.first_mid (hl.reverse ha hb)
      ((lift_unit (trace_root_pd g.pd).isUnit).mul (lift_unit g.unit)) (liftC κ) lift_norm
      (fun _ h => (g.prices hq h).2.2.2) (fun X h =>
      (tack_comm (g.free (supported_mono hx h)).1).mul_right (tack_comm (hp X h)))⟩

theorem CoastEnds.inner_windows (g : CoastEnds b p q P W) (hq : Factors p.right.insideᶜ q)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Supported e p.middle (lay q A)) (hd : Supported e p.middle (lay q B))
    (hl : LocEcho q A B p.second.belt b k) :
    EchoWindow A B (ContinuousLinearMap.id ℂ _) (traceRoot W) (b.err k) (b.time k) b.long ∧
    EchoWindow A B (liftC κ) W (b.err k) (b.time k) b.long :=
  ⟨loc_window (p := p) ha hb hc hd p.gaps.second_mid hl (trace_root_pd g.pd).isUnit
    (ContinuousLinearMap.id ℂ _) (fun _ => le_rfl) (fun _ h => (g.prices hq h).1)
    (fun _ h => (g.free (supported_mono p.gaps.far_back h)).1),
   loc_window (p := p) ha hb hc hd p.gaps.second_mid hl g.pd.isUnit (liftC κ) lift_norm
    (fun _ h => (g.prices hq h).2.1) (fun _ h => (g.free (supported_mono p.gaps.far_back h)).2)⟩

end TwoD.B

