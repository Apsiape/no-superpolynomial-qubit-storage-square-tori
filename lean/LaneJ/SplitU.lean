import LaneJ.Projected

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

open Set
variable {p : Front d} {Y₁ Y₂ : ℝ → Alg d}


theorem putBack_one (hf : IsUnit F) (hv : rotation X) :
    putBack F X 1 = 1 := by
  rw [putBack,mul_one,hv.1,mul_one,inv_left hf]

theorem putBack_mul (hf : IsUnit F) (hv : rotation X) :
    putBack F X (Y*Z) = putBack F X Y * putBack F X Z := by
  rw [putBack,putBack,putBack,similarity_product _ _ F hf]
  simp only [mul_assoc]
  rw [← mul_assoc Xᴴ X, hv.2,one_mul]

theorem putBack_neg (F X Y : Alg d) : putBack F X (-Y) = -(putBack F X Y) := by
  simp only [putBack,mul_neg,neg_mul]

theorem putBack_inv (hf : IsUnit F) (hv : rotation X) (hy : IsUnit Y) :
    (putBack F X Y)⁻¹ = putBack F X Y⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← putBack_mul hf hv,inv_left hy,putBack_one hf hv]

theorem putBack_deriv (hu : HasDerivAt Y₁ Y t) :
    HasDerivAt (fun u => putBack F X (Y₁ u)) (putBack F X Y) t :=
  (((hu.const_mul X).mul_const Xᴴ).const_mul F⁻¹).mul_const F

theorem putBack_end (hd : FrontData a h r k A B F T m p) (hv : rotation m.V)
    (hc : SectorCuts G₀ T m) :
    (remaining a h r k p F m.V).path 1 = unitDiff F m.V (T.Uf*T.Un) := by
  obtain ⟨he,hu,hn⟩ := hd.endpoints
  simp only [remaining,putBack,he,hu,hn,unitDiff,conjTranspose_mul,
    rotation_inv hc.near,rotation_inv hc.far,mul_assoc]
  rw [← mul_assoc m.V m.Vᴴ,hv.1,one_mul]

set_option maxHeartbeats 250000 in
theorem putBack_fwd (hf : IsUnit F) (hv : rotation m.V)
    (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1) :
    let G := remaining a h r k p F m.V
    HasDerivAt G.path (pathH G t * G.path t) t := by
  dsimp only
  rw [front_total hd ht]
  simp only [remaining]
  rw [← putBack_mul hf hv]
  have hy := moved_ode hd.near (partial_motion hd) ht
  have hz := putBack_deriv (F := F) (X := m.V) hy
  exact hz

theorem putBack_bwd (hf : IsUnit F) (hv : rotation m.V)
    (hd : FrontData a h r k A B F T m p) (ht : t ∈ Icc (0:ℝ) 1) :
    let G := remaining a h r k p F m.V
    HasDerivAt (fun u => (G.path u)⁻¹) ((G.path t)⁻¹ * (-pathH G t)) t := by
  let W := fun u => (p.far u)⁻¹*p.retained u
  have hw : Motion (transported p) W := partial_motion hd
  have hi (u : ℝ) (hn : IsUnit (p.near u)) (hwu : IsUnit (W u)) :
      ((remaining a h r k p F m.V).path u)⁻¹ =
        putBack F m.V ((W u)⁻¹*p.near u) := by
    change (putBack F m.V ((p.near u)⁻¹*W u))⁻¹ = _
    rw [putBack_inv hf hv ((IsUnit.of_mul_eq_one _ (inv_left hn)).mul hwu),reverse_rel hn hwu]
  dsimp only
  rw [front_total hd ht,hi t (path_unit hd.near ht) (path_unit hw ht),mul_neg,
    ← putBack_mul hf hv,← putBack_neg]
  refine (putBack_deriv (reversed_ode hd.near hw ht)).congr_of_eventuallyEq ?_
  filter_upwards [unit_neighborhood hd.near ht,unit_neighborhood hw ht] with u h₁ h₂
  exact hi u h₁ h₂

theorem factor_left (ha : 0 ≤ A) (hf : IsUnit F) (hc : SectorCuts G₀ T m)
    (hd : FrontData a h r k A B F T m p) :
    Comparison a h r k .averageU A B (unitDiff F m.V (T.Uf*T.Un)) := by
  have hV := hc.truncated
  have hi := (unitary_norms hV).1
  have hU : IsUnit (T.Uf*T.Un)ᴴ := by
    rw [conjTranspose_mul]
    exact (IsUnit.of_mul_eq_one _ hc.near.2).mul (IsUnit.of_mul_eq_one _ hc.far.2)
  refine ⟨remaining a h r k p F m.V,⟨?_,putBack_end hd hV hc,history_unit hf (hi.mul hU),
    fun _ ht => putBack_fwd hf hV hd ht,fun _ ht => putBack_bwd hf hV hd ht,
    fun _ ht _ hs _ hz => missing_sites hd ht hs hz,
    fun _ ht _ hs _ hz => direct_cost hd ht hs hz⟩,projected_support ha hd⟩
  simp only [remaining,hd.near.start,hd.far.start,hd.whole.start,unit_inv_one,one_mul]
  exact putBack_one hf hV

theorem paired_equations (ha : 0 ≤ A) (hf : IsUnit F) (hc : SectorCuts G₀ T m)
    (hs : Sublists a h r k T m) (he : FilterEqs a h r k A B F T m)
    (hu : 60*h < r → ∃ p, FrontData a h r k A B F T m p) :
    Lists a h r k T m ∧ Equations a h r k A B F T m := by
  refine ⟨⟨hs,?_⟩,he,?_⟩
  · by_cases hr : r ≤ 60*h
    · rw [hs.exactNear hr]; exact sup_one ..
    obtain ⟨p,hp⟩ := hu (not_le.mp hr)
    rw [← hp.endpoints.2.2]
    exact projected_at hp ⟨zero_le_one,le_rfl⟩
  · intro hr
    obtain ⟨p,hp⟩ := hu hr
    exact factor_left ha hf hc hp

end TwoD.J
