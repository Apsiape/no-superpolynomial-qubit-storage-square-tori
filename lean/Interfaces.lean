import Statements
import Mathlib.MeasureTheory.Integral.IntegrableOn
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def lePSD (A B : Op ι) := (B - A).PosSemidef
def Close (ε : ℝ) (A B : Op ι) := lePSD ((1 - ε) • B) A ∧ lePSD A ((1 + ε) • B)
def Supported (d : Sites S) (s : Finset S) (X : Alg d) := ∃ A, X = embed d s A
def turn (H : Op ι) (t : ℝ) (X : Op ι) :=
  adCalc H (fun ω => Complex.exp (Complex.I * t * ω)) X
def kick (K : Op ι) (s : ℝ) (X : Op ι) := boltz (-s) K * X * boltz s K
def vol (S : Type) [Fintype S] : ℝ := Fintype.card S
def central (b : Bounds) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (h : Interaction d),
    Bounded b β h → ∀ (F : Tests d) (X : Alg d), HC X →
    let W := G β (energy h)
    defect W X ≤ C * vol S * (grad F W X)^(alpha b / 2)
def ClassicalLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Op ι), W.PosDef → hsSq W = 1 →
    ∀ E X A, thermal (W * W) E → Ratio W E X A →
    (∀ i, defect W (A i) ≤ ε) → (∀ i j, rightNorm W (bracket (A i) (A j)) ≤ ε) →
    ∀ R, score E id R < 1/2 + δ
def adjAct (R : Channel ι κ) (Y : Op κ) := ∑ j, (R.K j)ᴴ * Y * R.K j
def trOut (X : Op (ι × κ)) : Op ι := Matrix.of fun i j => ∑ a, X (i,a) (j,a)
def tilt (β : ℝ) (H J : Op ι) := kick H (β / 4) J
def kernel (β t : ℝ) := (β * Real.cosh (2 * Real.pi * t / β))⁻¹
def observed (β : ℝ) (H J X : Op ι) :=
  ∫ t : ℝ, kernel β t * kmsNorm (G β H) (bracket (turn H t (tilt β H J)) X)^2
def realAvg (c : Convention) (f : ℝ → ℝ) :=
  match c with
  | .linewidth _ _ => (∫ t in Set.Icc (-1 : ℝ) 1, f t) / 2
  | .frequency .. => ∫ t : ℝ, f t
def obsForm (c : Convention) (β : ℝ) (H : Alg d) (l : Letters d) (X : Alg d) :=
  ∑ x, ∑ j, realAvg c fun z =>
    observed β H (adCalc H (fun ω => multiplier β z ω c) (site d x (l.A x j))) X
def WordAt (F : Tests d) (H : Alg d) (n : ℕ) (U : Alg d) : Prop :=
  ∃ f : Fin n → Alg d, U = (List.ofFn f).prod ∧
    ∀ i, ∃ x a t, f i = turn H t (letter F x a)
def closeTo (W X Y : Op ι) (r : ℝ) := rightNorm W (X - Y) ≤ r
def ballOn {L : ℕ} (s : Finset (Torus L)) (j : ℕ) :=
  Finset.univ.filter fun y => ∃ x ∈ s, torusDist x y ≤ j
def sq {L : ℕ} (x : Torus L) (n : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun y => (y.1.val + L - x.1.val) % L < n ∧
    (y.2.val + L - x.2.val) % L < n
def cutKernel (z : ℂ) := Complex.exp (-Complex.cosh z) /
  (∫ t : ℝ, Real.exp (-Real.cosh t) : ℝ)
def cutFreq (w : ℝ) := ∫ t : ℝ, cutKernel t * Complex.exp (Complex.I * t * w)
def cutA (w : ℝ) : ℂ := (cutFreq w - 1) / w
def cutB (w : ℝ) : ℂ := if w = 0 then -1/2 else (1 - Real.exp (w/2) * cutFreq w) / w
def rel (A B : Op ι) := A⁻¹ * B
def amp (G D : Op ι) := G * D * Gᴴ
def mass (s : Op ι) := (trace s).re
def smear (f : ℝ → ℂ) (a t w : ℝ) :=
  ∫ v : ℝ, Complex.exp (-(v^2 / (4*a) : ℝ) - Complex.I*w*v) * f (t+v)
def smooth (H X : Op ι) :=
  (Real.sqrt (2*Real.pi))⁻¹ • ∫ t : ℝ, Real.exp (-t^2/2) • turn H t X

def correction {A : Type} [Ring A] : List (A × A) → A
  | [] => 0
  | (u,m) :: xs => (u-m) * (xs.map Prod.snd).prod + u * correction xs

def flagQ (z : ℝ) := (1 - 4*z)/(1+z)
def slack (z : ℝ) (T U : Op ι) := (1-4*z) • T - flagQ z • U
def remainder (z : ℝ) (T U : Op ι) := T - (2*(1-4*z)) • T + flagQ z • U
def bitMult (b : Bool) : ℝ := if b then 2 else 0
def recordCoeff (m : ℕ) (bits : List Bool) :=
  (1:ℝ)/2 - ((m:ℝ)+1)/2 * (bits.map bitMult).prod

end TwoD
