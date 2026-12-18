import Statements
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Arbitrary writes, v2.1.0. Parameters are physical time and physical energy. -/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical
namespace TwoD

abbrev SuperC (ι : Type) [Fintype ι] [DecidableEq ι] := Op ι →L[ℂ] Op ι
abbrev Propagator (ι : Type) [Fintype ι] [DecidableEq ι] := ℝ → ℝ → SuperC ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def TraceDual (L : Op ι → Op ι) (A : SuperC ι) : Prop :=
  ∀ ρ X, trace (A ρ * X) = trace (ρ * L X)

def GibbsStationary (β : ℝ) (H : Op ι) (L : Op ι → Op ι) : Prop :=
  ∀ X, trace (gibbs β H * L X) = 0

/-- State maps on 0 ≤ u ≤ v. Both differential equations hold as map identities. -/
structure Evolves (L : Path ι) (P : Propagator ι) : Prop where
  initial : ∀ u : ℝ, 0 ≤ u → P u u = 1
  forwardAC : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    AbsolutelyContinuousOnInterval (fun t => P t u) u v
  backwardAC : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    AbsolutelyContinuousOnInterval (P v) u v
  forward : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ∀ᵐ t ∂volume.restrict (Ioo u v),
    ∃ A, TraceDual (L t) A ∧ HasDerivAt (fun s => P s u) (A * P t u) t
  backward : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ∀ᵐ t ∂volume.restrict (Ioo u v),
    ∃ A, TraceDual (L t) A ∧ HasDerivAt (P v) (-(P v t * A)) t

def rotation (H : Op ι) (t : ℝ) : SuperC ι := LinearMap.toContinuousLinearMap
  { toFun := fun X => NormedSpace.exp ((Complex.I * t) • H) * X *
      NormedSpace.exp ((-(Complex.I * t)) • H)
    map_add' := by intros; simp only [mul_add, add_mul]
    map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

def Rotations (H : Op ι) := ↥(closure (range (rotation H)))

instance rotationsTopology (H : Op ι) : TopologicalSpace (Rotations H) :=
  inferInstanceAs (TopologicalSpace ↥(closure (range (rotation H))))

instance rotationsMeasurable (H : Op ι) : MeasurableSpace (Rotations H) := borel _

instance rotationsBorel (H : Op ι) : BorelSpace (Rotations H) := ⟨rfl⟩

instance rotationsT2 (H : Op ι) : T2Space (Rotations H) :=
  inferInstanceAs (T2Space ↥(closure (range (rotation H))))

def rotMap {H : Op ι} (U : Rotations H) : SuperC ι := U.val

def idRotation (H : Op ι) : Rotations H :=
  ⟨rotation H 0, subset_closure (mem_range_self 0)⟩

/-- Normalised left invariance under every member of the closure. -/
def HaarLaw (H : Op ι) (μ : Measure (Rotations H)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ V : Rotations H, ∃ τ : Rotations H → Rotations H,
    (∀ U, rotMap (τ U) = rotMap V * rotMap U) ∧ Measurable τ ∧ μ.map τ = μ

variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}

def AveragedFloor (conv : Convention) (c β : ℝ) (H : Alg e) (F : Tests e)
    (L : Alg e → Alg e) (μ : Measure (Rotations H)) : Prop :=
  ∀ X, c * (∫ U, D conv β H (orthList F) (rotMap U X) ∂μ) ≤ -(kms (G β H) X (L X)).re

structure Averaged (conv : Convention) (c β : ℝ) (H : Alg e) (L : Path (Config e))
    (P : Propagator (Config e)) (μ : ℝ → Measure (Rotations H)) : Prop where
  evolves : Evolves L P
  markov : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Markov (L t)
  stationary : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), GibbsStationary β H (L t)
  probability : ∀ t ≥ 0, IsProbabilityMeasure (μ t)
  measurable : ∀ s, MeasurableSet s →
    AEMeasurable (fun t => μ t s) (volume.restrict (Ici (0 : ℝ)))
  floor : ∃ F : Tests e, ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
    AveragedFloor conv c β H F (L t) (μ t)

def TheoremD_statement : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ b : ℝ, 0 < b ∧ ∀ (conv : Convention) (c : ℝ), 0 < c →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 1 ≤ N₀ ∧ ∀ L : ℕ, N₀ ≤ L^2 →
      ∀ T : ℝ, ((L^2 : ℕ) : ℝ) ^ b ≤ T →
      ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
      ∀ M P μ, Averaged conv c β (energy h) M P μ →
      ∀ (E : Channel Bit (Config e)) (R : Channel (Config e) Bit),
        let N : ℝ := (L^2 : ℕ)
        score E (P T 0) R ≤ 1/2 + 1/(2*N) + C * N^(-8 : ℝ)

def NonvacuityD_statement : Prop :=
  ∀ (d₀ L : ℕ), 2 ≤ d₀ → 1 ≤ L → ∀ (β a : ℝ), 0 < β → ∀ ha : 0 < a,
    ∃ (e : Sites (Torus L)) (h : Interaction e) (F : Tests e)
      (P : Propagator (Config e)) (E : Channel Bit (Config e)) (R : Channel (Config e) Bit),
      Sheet d₀ 0 0 0 h ∧ energy h = 0 ∧
      Averaged (.linewidth a ha) 1 β (energy h)
        (fun _ => refGen (.linewidth a ha) β (energy h) (orthList F)) P
        (fun _ => Measure.dirac (idRotation (energy h))) ∧
      score E (P 0 0) R = 1

/-- Distinct output-minus-input gaps, including the diagonal pairs. -/
def energyGaps (H : Op ι) : Finset ℝ :=
  if h : H.IsHermitian then
    Finset.univ.image fun p : ι × ι => h.eigenvalues p.1 - h.eigenvalues p.2
  else ∅

def component (H : Op ι) (w : ℝ) (A : Op ι) : Op ι :=
  adCalc H (fun v => if v = w then 1 else 0) A

def daviesRate (β w : ℝ) := min 1 (Real.exp (-β*w))

def davies (κ β : ℝ) (H : Alg e) (F : Tests e) (X : Alg e) : Alg e :=
  ∑ x, ∑ j, ∑ w ∈ energyGaps H,
    dissipator (Real.sqrt (κ * daviesRate β w) • component H w (letter F x j)) X

def Corollary35_statement : Prop :=
  ∀ (β a κ : ℝ), 0 < β → ∀ ha : 0 < a, 0 < κ →
    ∀ (L : ℕ), 1 ≤ L → ∀ (e : Sites (Torus L)) (h : Interaction e) (F : Tests e),
    let H := energy h
    let c := κ * Real.exp (-(β^2)/(32*a))
    ∃ μ : Measure (Rotations H), HaarLaw H μ ∧ 0 < c ∧
      ∀ (B : Path (Config e)),
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), Markov (B t) ∧ GibbsStationary β H (B t)) →
      let M := fun t X => davies κ β H F X + B t X
      (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
        Markov (M t) ∧ GibbsStationary β H (M t) ∧ AveragedFloor (.linewidth a ha) c β H F (M t) μ) ∧
      ∀ P, Evolves M P → Averaged (.linewidth a ha) c β H M P (fun _ => μ)

end TwoD
