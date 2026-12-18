import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Two-dimensional storage, v1.0.0. Shared definitions and targets.
The generated Challenge contains this file verbatim. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder
namespace TwoD

abbrev Op (ι : Type) := Matrix ι ι ℂ
abbrev Bit := Fin 2
abbrev Axis := Fin 3
abbrev Torus (L : ℕ) := Fin L × Fin L

def cycleDist {L : ℕ} (a b : Fin L) : ℕ :=
  let n := (a.val - b.val) + (b.val - a.val)
  min n (L - n)

def torusDist {L : ℕ} (x y : Torus L) : ℕ :=
  max (cycleDist x.1 y.1) (cycleDist x.2 y.2)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def bracket (A B : Op ι) := A * B - B * A
def hsSq (A : Op ι) : ℝ := (trace (Aᴴ * A)).re
def hs (A : Op ι) : ℝ := Real.sqrt (hsSq A)
def HC (A : Op ι) := A.IsHermitian ∧ ‖A‖ ≤ 1
def boltz (β : ℝ) (H : Op ι) := NormedSpace.exp ((-β : ℝ) • H)
def partition (β : ℝ) (H : Op ι) := (trace (boltz β H)).re
def gibbs (β : ℝ) (H : Op ι) := (partition β H)⁻¹ • boltz β H
def G (β : ℝ) (H : Op ι) := (Real.sqrt (partition β H))⁻¹ • boltz (β / 2) H
/-- W is the square root of the weight. -/
def rightNorm (W A : Op ι) := hs (A * W)
def kms (W X Y : Op ι) : ℂ := trace (W * Xᴴ * W * Y)
def kmsNorm (W X : Op ι) := Real.sqrt (kms W X X).re
def defect (W A : Op ι) := hs (bracket A W)

variable {S : Type} [Fintype S] [DecidableEq S]
/-- Site dimensions and computational tensor basis. -/
structure Sites (S : Type) where
  dim : S → ℕ
  pos : ∀ x, 0 < dim x

abbrev Local (d : Sites S) (x : S) := Fin (d.dim x)
abbrev Config (d : Sites S) := (x : S) → Local d x
abbrev Alg (d : Sites S) := Op (Config d)
abbrev Piece (d : Sites S) (s : Finset S) := (x : s) → Local d x.val

def embed (d : Sites S) (s : Finset S) (A : Op (Piece d s)) : Alg d :=
  Matrix.of fun i j => if ∀ x ∉ s, i x = j x then
    A (fun x => i x.val) (fun x => j x.val) else 0

def site (d : Sites S) (x : S) (A : Op (Local d x)) : Alg d :=
  Matrix.of fun i j => if ∀ y, y ≠ x → i y = j y then A (i x) (j x) else 0

structure Interaction (d : Sites S) where
  count : ℕ
  supp : Fin count → Finset S
  term : Fin count → Alg d
  herm : ∀ i, (term i).IsHermitian
  localTerm : ∀ i, ∃ A, term i = embed d (supp i) A

variable {d : Sites S}

def energy (h : Interaction d) : Alg d := ∑ i, h.term i
def incidence (h : Interaction d) (x : S) :=
  (Finset.univ.filter fun i => x ∈ h.supp i).card

structure Bounds where
  d₀ : ℕ
  m₀ : ℕ
  I₀ : ℕ
  J₀ : ℝ
  hm : 1 ≤ m₀
  hI : 1 ≤ I₀
  hJ : 1 ≤ J₀

def Bounded (b : Bounds) (β : ℝ) (h : Interaction d) : Prop :=
  (∀ x, d.dim x ≤ b.d₀ ∧ incidence h x ≤ b.I₀) ∧
  ∀ i, (h.supp i).card ≤ b.m₀ ∧ ‖β • h.term i‖ ≤ b.J₀

def Sheet {L : ℕ} {e : Sites (Torus L)} (d₀ : ℕ) (r J : ℝ) (z : ℕ)
    (h : Interaction e) : Prop :=
  (∀ x, e.dim x ≤ d₀ ∧ incidence h x ≤ z) ∧
  ∀ i, ‖h.term i‖ ≤ J ∧ ∀ x ∈ h.supp i, ∀ y ∈ h.supp i, (torusDist x y : ℝ) ≤ r

def s₀ (b : Bounds) : ℝ := (4 * b.m₀ * b.I₀ * b.J₀)⁻¹
def alpha (b : Bounds) := 2 * s₀ b / (1 + 2 * s₀ b)
def xi (b : Bounds) := alpha b * (4 * s₀ b / (1 + 4 * s₀ b))

abbrev Labels (d : Sites S) (x : S) := Fin (d.dim x ^ 2)
structure Tests (d : Sites S) where
  F : (x : S) → Labels d x → Op (Local d x)
  herm : ∀ x a, (F x a).IsHermitian
  ortho : ∀ x a b, trace (F x a * F x b) = if a = b then 1 else 0

def letter (F : Tests d) (x : S) (a : Labels d x) := site d x (F.F x a)
def grad (F : Tests d) (W X : Alg d) :=
  ∑ x, ∑ a, hsSq (bracket (letter F x a) X * W)
def jointG (W : Op ι) : Op (ι × Bit) := W ⊗ₖ ((Real.sqrt 2)⁻¹ • (1 : Op Bit))
def jointGrad (F : Tests d) (W : Alg d) (X : Op (Config d × Bit)) :=
  ∑ x, ∑ a, hsSq (bracket (letter F x a ⊗ₖ (1 : Op Bit)) X * jointG W)

/- §1. Channels act on states. No ancillary dimension bound on a Kraus list. -/
structure Channel (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  count : ℕ
  K : Fin count → Matrix κ ι ℂ
  tp : ∑ j, (K j)ᴴ * K j = 1

def Channel.act (E : Channel ι κ) (X : Op ι) : Op κ := ∑ j, E.K j * X * (E.K j)ᴴ
def thermal (σ : Op ι) (E : Channel Bit ι) := E.act ((2 : ℂ)⁻¹ • 1) = σ
def bell : Op (Bit × Bit) := Matrix.of fun i j =>
  if i.1 = i.2 ∧ j.1 = j.2 then (2 : ℂ)⁻¹ else 0

def withRef (T : Op ι → Op κ) (X : Op (ι × Bit)) : Op (κ × Bit) :=
  Matrix.of fun i j => T (Matrix.of fun a b => X (a, i.2) (b, j.2)) i.1 j.1

def score (E : Channel Bit ι) (T : Op ι → Op ι) (R : Channel ι Bit) : ℝ :=
  (trace (bell * withRef (R.act ∘ T ∘ E.act) bell)).re

def pauli : Axis → Op Bit := ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]

def VectorBound (A : Axis → Op ι) : Prop :=
  ∀ v : Axis → ℝ, ∑ i, (v i)^2 = 1 → ‖∑ i, v i • A i‖ ≤ 1

/-- (C5) as an output predicate, not an alternative definition of a thermal write. -/
def Ratio (W : Op ι) (E : Channel Bit ι) (X : Op (ι × Bit)) (A : Axis → Op ι) : Prop :=
  withRef E.act bell = jointG W * X * jointG W ∧ X.PosSemidef ∧
  ((4 : ℂ) • (1 : Op (ι × Bit)) - X).PosSemidef ∧
  X = 1 + ∑ i, A i ⊗ₖ (pauli i)ᵀ ∧ (∀ i, HC (A i)) ∧ VectorBound A

/- §3.1. Reference and the material-only floor. -/
inductive Profile where
  | cutoff
  | gaussian (width scale : ℝ) (hw : 0 < width) (hs : 0 < scale)

inductive Convention where
  | linewidth (a : ℝ) (ha : 0 < a)
  | frequency (σE : ℝ) (hE : 0 < σE) (c : ℂ) (hc : c ≠ 0) (profile : Profile)

structure Floor where
  kind : Convention
  r₀ : ℝ
  f₀ : ℝ
  hr : 0 < r₀
  hf : 0 < f₀

def gamma (β σE ν : ℝ) : Profile → ℝ
  | .cutoff => Real.exp (-β * max (ν + β * σE^2 / 2) 0)
  | .gaussian w c _ _ =>
    c * Real.exp (-((ν + β * (σE^2 + w^2) / 2)^2) / (2 * w^2))

def multiplier (β t ω : ℝ) : Convention → ℂ
  | .linewidth a _ => Complex.exp ((-a * ω^2 - β * ω / 4 : ℝ) + Complex.I * t * ω)
  | .frequency σE _ c _ p => c * Real.sqrt (gamma β σE t p) *
      Real.exp (-((ω - t)^2) / (4 * σE^2))

/-- Spectral calculus for ad_H. In the zero eigenspace all gaps are zero.
The last branch is unreachable for a sum of Hermitian terms. -/
def adCalc (H : Op ι) (f : ℝ → ℂ) (A : Op ι) : Op ι :=
  if H = 0 then f 0 • A else
  if h : H.IsHermitian then
    let U : Op ι := h.eigenvectorUnitary
    U * (Matrix.of fun i j =>
      f (h.eigenvalues i - h.eigenvalues j) * (Uᴴ * A * U) i j) * Uᴴ
  else 0

structure Letters (d : Sites S) where
  count : S → ℕ
  A : (x : S) → Fin (count x) → Op (Local d x)
  herm : ∀ x j, (A x j).IsHermitian

def orthList (F : Tests d) : Letters d := ⟨fun x => d.dim x ^ 2, F.F, F.herm⟩

def Frame (f : ℝ) (l : Letters d) : Prop :=
  ∀ x (Z : Op (Local d x)), Z.IsHermitian → trace Z = 0 →
    f * (trace (Z * Z)).re ≤ ∑ j, ‖trace (l.A x j * Z)‖ ^ 2

def dissipator (J X : Op ι) : Op ι :=
  Jᴴ * X * J - (2 : ℂ)⁻¹ • (Jᴴ * J * X + X * (Jᴴ * J))

def average (c : Convention) (Y : ℝ → Op ι) : Op ι :=
  match c with
  | .linewidth _ _ => (2 : ℝ)⁻¹ • ∫ t in Set.Icc (-1 : ℝ) 1, Y t
  | .frequency .. => ∫ t : ℝ, Y t

def jumpSum (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d)
    (P : Alg d → Alg d) : Alg d :=
  ∑ x, ∑ j, average c fun t =>
    P (adCalc H (fun ω => multiplier β t ω c) (site d x (l.A x j)))

def refGen (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (X : Alg d) :=
  let M := jumpSum c β H l fun J => Jᴴ * J
  let B := (Complex.I / 2) • adCalc H (fun ω => (Real.tanh (β * ω / 4) : ℂ)) M
  Complex.I • bracket B X + jumpSum c β H l (fun J => dissipator J X)

def D (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (X : Alg d) :=
  -(kms (G β H) X (refGen c β H l X)).re

def Markov (M : Op ι → Op ι) : Prop :=
  ∃ (K : Op ι) (_ : K.IsHermitian) (n : ℕ) (J : Fin n → Op ι),
    ∀ X, M X = Complex.I • bracket K X + ∑ j, dissipator (J j) X

def SymmetricKMS (W : Op ι) (M : Op ι → Op ι) : Prop :=
  ∀ X Y, kms W X (M Y) = kms W (M X) Y

def FloorAt (p : Floor) (β : ℝ) (H : Alg d) (l : Letters d) (L : Alg d → Alg d) : Prop :=
  (∃ (s : ℝ) (M : Alg d → Alg d), Markov M ∧ SymmetricKMS (G β H) M ∧
    ∀ X, L X = s • (Complex.I • bracket H X) + M X) ∧
  ∀ X, p.r₀ * D p.kind β H l X ≤ -(kms (G β H) X (L X)).re

abbrev Path (ι : Type) := ℝ → Op ι → Op ι
/-- Strong continuity of the state trajectory on the full half-line.
On each compact interval only finitely many breakpoints are allowed.
Trace against *every* observable to express the dual differential equation. -/
def Evolution (L T : Path ι) : Prop :=
  T 0 = id ∧ (∀ ρ, ContinuousOn (fun t => T t ρ) (Set.Ici 0)) ∧
  (∃ B : ℝ, ∀ t ≥ 0, ∀ X, ‖L t X‖ ≤ B * ‖X‖) ∧
  ∀ b : ℝ, 0 < b → ∃ breaks : Finset ℝ, ∀ t ∈ Set.Ioo 0 b, t ∉ breaks →
    (∀ X, ContinuousAt (fun u => L u X) t) ∧
    ∀ ρ X, HasDerivAt (fun u => trace (T u ρ * X)) (trace (T t ρ * L t X)) t

def Contact (p : Floor) (β : ℝ) (H : Alg d) (T : Path (Config d)) : Prop :=
  ∃ (l : Letters d) (L : Path (Config d)), Frame p.f₀ l ∧
    (∀ t ≥ 0, FloorAt p β H l (L t)) ∧ Evolution L T

/- Main targets. -/
def TheoremA_statement : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Floor) (δ : ℝ), 0 < δ →
    ∃ N₀ : ℕ, ∀ (L : ℕ), 1 ≤ L → N₀ ≤ L^2 →
      ∀ t : ℝ, ((L^2 : ℕ) : ℝ) ^ K ≤ t →
      ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
      ∀ T, Contact p β (energy h) T →
      ∀ E, thermal (gibbs β (energy h)) E →
      ∀ R, score E (T t) R < 1/2 + δ

def TheoremB_statement : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ θ : ℝ, 0 < θ ∧ ∀ p : ℝ, 0 < p →
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ L : ℕ, 1 ≤ L →
      ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
      ∀ (F : Tests e) (X Y : Alg e), HC X → HC Y →
      let W := G β (energy h)
      let N : ℝ := (L^2 : ℕ)
      rightNorm W (bracket X Y) ≤ C * N^a * (grad F W X + grad F W Y)^θ + C * N^(-p)

def weight (W U : Op ι) (i : ι) : ℝ := ((Uᴴ * Wᴴ * W * U) i i).re
def measurement (W U X : Op ι) :=
  U * diagonal (fun i => (Uᴴ * Wᴴ * X * W * U) i i / (weight W U i : ℂ)) * Uᴴ

def TheoremC_statement : Prop :=
  ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β →
    ∃ C a ν : ℝ, 0 < C ∧ 0 < a ∧ 0 < ν ∧ ∀ L : ℕ, 1 ≤ L →
    ∀ (e : Sites (Torus L)) (h : Interaction e), Sheet d₀ r J z h →
    let W := G β (energy h)
    ∃ U : Matrix.unitaryGroup (Config e) ℂ, (∀ i, 0 < weight W U i) ∧
      ∀ (F : Tests e) (X : Alg e), HC X →
      rightNorm W (X - measurement W U X) ≤
        C * ((L^2 : ℕ) : ℝ)^a * (Real.sqrt (grad F W X))^ν

/-- A read at time t. The output triple is not part of this input. -/
def Success (p : Floor) (β δ t : ℝ) (H : Alg d) : Prop :=
  ∃ (T : Path (Config d)) (E : Channel Bit (Config d)) (R : Channel (Config d) Bit),
    Contact p β H T ∧ thermal (gibbs β H) E ∧ 1/2 + δ ≤ score E (T t) R

def Rated (b : Bounds) (C β δ t : ℝ) (H : Alg d) (F : Tests d) (A : Axis → Alg d) : Prop :=
  let W := G β H
  let N : ℝ := Fintype.card S
  ∃ (E : Channel Bit (Config d)) (R : Channel (Config d) Bit) (X : Op (Config d × Bit)),
    thermal (gibbs β H) E ∧ Ratio W E X A ∧
    1/2 + δ - C * N * t^(-alpha b / 2) ≤ score E id R ∧
    jointGrad F W X + ∑ i, grad F W (A i) ≤ C * N * t^(-xi b)

def Rate (b : Bounds) (β : ℝ) (p : Floor) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (e : Sites S) (h : Interaction e),
    Bounded b β h → ∀ (F : Tests e) (δ t : ℝ), 0 < δ → 1 ≤ t →
    Success p β δ t (energy h) → ∃ A, Rated b C β δ t (energy h) F A

def Superpoly (N t : ℕ → ℝ) : Prop :=
  Tendsto N atTop atTop ∧ ∀ a : ℝ, 0 < a → Tendsto (fun n => t n / (N n)^a) atTop atTop

/-- The lower limit assertion for *any* sequence of rate witnesses, with
an explicit further subsequence and fixed ordered pair. -/
def PairLimit (b : Bounds) (β C : ℝ) : Prop :=
  ∀ (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    (e : ∀ n, Sites (S n)) (h : ∀ n, Interaction (e n)) (F : ∀ n, Tests (e n))
    (δ : ℝ) (t : ℕ → ℝ) (A : ∀ n, Axis → Alg (e n)),
    0 < δ → Superpoly (fun n => Fintype.card (S n)) t →
    (∀ n, Bounded b β (h n) ∧ 1 ≤ t n ∧
      Rated b C β δ (t n) (energy (h n)) (F n) (A n)) →
    let c := fun n i j => rightNorm (G β (energy (h n))) (bracket (A n i) (A n j))
    ∃ ε : ℝ, 0 < ε ∧ (∀ᶠ n in atTop, ∃ i j, ε ≤ c n i j) ∧
      ∃ (i j : Axis) (φ : ℕ → ℕ), i ≠ j ∧ StrictMono φ ∧ ∀ n, ε ≤ c (φ n) i j

def Proposition34_statement : Prop :=
  ∀ (b : Bounds) (β : ℝ), 0 < β → ∀ p : Floor,
    ∃ C : ℝ, 0 < C ∧ Rate b β p C ∧ PairLimit b β C

def lineFloor (a : ℝ) (ha : 0 < a) : Floor :=
  ⟨.linewidth a ha, 1, 1, one_pos, one_pos⟩

def Nonvacuity_statement : Prop :=
  ∀ (d₀ L : ℕ), 2 ≤ d₀ → 1 ≤ L → ∀ (β a : ℝ), 0 < β → ∀ ha : 0 < a,
    ∃ (e : Sites (Torus L)) (h : Interaction e) (l : Letters e)
      (T : Path (Config e)) (E : Channel Bit (Config e)) (R : Channel (Config e) Bit),
      Sheet d₀ 0 0 0 h ∧ energy h = 0 ∧ Frame 1 l ∧
      let M := refGen (.linewidth a ha) β (energy h) l
      Markov M ∧ SymmetricKMS (G β (energy h)) M ∧ FloorAt (lineFloor a ha) β (energy h) l M ∧
      Evolution (fun _ => M) T ∧ thermal (gibbs β (energy h)) E ∧ score E (T 0) R = 1

def Nontriviality_statement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (e : Sites S) (F : Tests e)
    (β a : ℝ), 0 < β → ∀ (ha : 0 < a) (X : Alg e),
    D (.linewidth a ha) β 0 (orthList F) X =
      (1/2 : ℝ) * ∑ x, ∑ j, (kmsNorm (G β (0 : Alg e)) (bracket (letter F x j) X))^2

end TwoD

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

namespace TwoD
theorem TheoremD : TheoremD_statement := by sorry
theorem NonvacuityD : NonvacuityD_statement := by sorry
theorem Corollary35 : Corollary35_statement := by sorry
end TwoD
