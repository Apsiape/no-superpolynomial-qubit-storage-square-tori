import LaneB.MapDraw
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem drawn_congr {s t v : Finset (Torus L)} {b c : Bool}
    (h : ∀ x ∈ t, route b s x = route c v x)
    {T : Alg e} (ht : Supported e t T) : drawn e b s T = drawn e c v T := by
  obtain ⟨A,rfl⟩ := ht
  have hh : chosen b s t = chosen c v t := Finset.image_congr h
  ext i j
  rw [drawn_embed,drawn_embed,embed_out,embed_out]
  have he (p : Config (doubled e)) :
      unpick e b s t (restrictCfg (chosen b s t) p) =
      unpick e c v t (restrictCfg (chosen c v t) p) := by
    funext x
    exact eq_of_heq (value_heq p (h x x.property))
  simp only [submatrix_apply,he,hh]

theorem drawn_fixed {s : Finset (Torus L)} {T : Alg e} (ht : Supported e sᶜ T) (b : Bool) :
    drawn e b s T = drawn e false ∅ T :=
  drawn_congr (fun x hx => by simp [route,Finset.mem_compl.mp hx]) ht

theorem drawn_herm {A : Alg e} (ha : A.IsHermitian) (b : Bool) (s : Finset (Torus L)) :
    (drawn e b s A).IsHermitian := by
  show _ᴴ = _
  rw [← drawn_adj,ha.eq]

theorem padded_herm {A : Alg e} (ha : A.IsHermitian) (b : Bool) (s : Finset (Torus L)) :
    (padded b s A).IsHermitian :=
  (drawn_herm ha b s).smul (by simp [IsSelfAdjoint])

theorem padded_support {A : Alg e} {t : Finset (Torus L)} (ha : Supported e t A)
    (b : Bool) (s : Finset (Torus L)) :
    Supported (doubled e) (chosen b s t) (padded b s A) :=
  supported_scale (drawn_support ha b s) _

theorem shadow_herm {A : Alg d} (ha : A.IsHermitian) (s : Finset S) :
    (averageOut s A).IsHermitian := by
  show _ᴴ = _
  rw [avg_adj,ha.eq]

theorem shadow_close {A U : Alg d} (ha : A.IsHermitian) (hu : U.IsHermitian)
    {s : Finset S} {z : ℝ}
    (h : ∀ T : Alg d, Supported d s T → boundedRel z (quad U T) (quad A T)) :
    Close z (averageOut sᶜ U) (averageOut sᶜ A) := by
  have hA : Supported d s (averageOut sᶜ A) := by simpa using avg_support sᶜ A
  have hU : Supported d s (averageOut sᶜ U) := by simpa using avg_support sᶜ U
  constructor
  · refine shadow_pos ((shadow_herm hu _).sub
      ((shadow_herm ha _).smul (show IsSelfAdjoint (1-z) by simp [IsSelfAdjoint])))
      (supported_sub hU (supported_scale hA _)) ?_
    intro T ht
    rw [quad_sub,quad_scale,shadow_quad _ ht,shadow_quad _ ht]
    exact sub_nonneg.mpr (h T ht).1
  · refine shadow_pos (((shadow_herm ha _).smul
      (show IsSelfAdjoint (1+z) by simp [IsSelfAdjoint])).sub (shadow_herm hu _))
      (supported_sub (supported_scale hA _) hU) ?_
    intro T ht
    rw [quad_sub,quad_scale,shadow_quad _ ht,shadow_quad _ ht]
    exact sub_nonneg.mpr (h T ht).2

theorem drawn_close {A : Alg e} {U : Alg (doubled e)} (ha : A.IsHermitian)
    (hu : U.IsHermitian) {s t : Finset (Torus L)} {z : ℝ} {b : Bool}
    (h : ∀ T : Alg e, Supported e t T → boundedRel z (quad U (drawn e b s T)) (quad A T)) :
    Close z (averageOut (chosen b s t)ᶜ U) (averageOut (chosen b s t)ᶜ (padded b s A)) := by
  apply shadow_close (padded_herm ha b s) hu
  intro X hx
  obtain ⟨T,ht,rfl⟩ := chosen_exists hx
  rw [quad_padded]
  exact h T ht


end TwoD.B
