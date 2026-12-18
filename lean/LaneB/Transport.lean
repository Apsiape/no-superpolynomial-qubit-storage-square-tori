import LaneB.StateMetric
import LaneB.Protected
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


structure Views (ι : Type) where
  x : Op ι
  y : Op ι
  u : Op ι
  v : Op ι

def forcedNear (D : Op ι) (X F : Views ι) (b : ℝ) :=
  gapCost D X.x F.x ≤ b ∧ gapCost D X.y F.y ≤ b ∧
  gapCost D X.u F.u ≤ b ∧ gapCost D X.v F.v ≤ b ∧
  gapCost D (X.x*X.y) (F.x*F.y) ≤ b ∧ gapCost D (X.v*X.u) (F.v*F.u) ≤ b

def repeatView (A B : Op ι) : Views ι := ⟨A,B,A,B⟩

def liftView (κ : Type) [DecidableEq κ] (A : Views ι) : Views (ι × κ) :=
  ⟨liftR κ A.x,liftR κ A.y,liftR κ A.u,liftR κ A.v⟩

def sameGaps (D : Op ι) (F : Views ι) (E : Op κ) (G : Views κ) :=
  gapCost D F.x F.u = gapCost E G.x G.u ∧
  gapCost D F.y F.v = gapCost E G.y G.v ∧
  gapCost D (F.x*F.y) (F.v*F.u) = gapCost E (G.x*G.y) (G.v*G.u)

theorem same_outside {D E : Op (ι × κ)} (he : trOut D = trOut E) (F : Views ι) :
    sameGaps D (liftView κ F) E (liftView κ F) := by
  simp only [sameGaps,liftView,← lift_mul,gap_lift,he,and_self]

def comparisonStep (D : Op ι) (X : Views ι) (E : Op κ) (Y : Views κ) (b : ℝ) :=
  ∃ F G, forcedNear D X F (2*b) ∧ forcedNear E Y G (2*b) ∧ sameGaps D F E G

theorem outside_step {D E : Op (ι × κ)} (he : trOut D = trOut E) {F : Views ι}
    {X Y : Views (ι × κ)} {b : ℝ} (hx : forcedNear D X (liftView κ F) (2*b))
    (hy : forcedNear E Y (liftView κ F) (2*b)) :
    comparisonStep D X E Y b :=
  ⟨_,_,hx,hy,same_outside he F⟩

def discrepancy (D : Op ι) (X : Views ι) :=
  gapCost D (X.x*X.y) (X.v*X.u) - gapCost D X.x X.u - gapCost D X.y X.v

theorem discrepancy_step {D : Op ι} {E : Op κ} {X : Views ι} {Y : Views κ} {b : ℝ}
    (hd : 0 ≤ D) (he : 0 ≤ E) (hs : comparisonStep D X E Y b) :
    discrepancy D X ≤ discrepancy E Y + 24*b := by
  obtain ⟨F,G,⟨h1,h2,h3,h4,h5,h6⟩,⟨k1,k2,k3,k4,k5,k6⟩,e1,e2,e3⟩ := hs
  have hA := gap_change hd he h5 h6 k5 k6 e3
  have hB := gap_change he hd k1 k3 h1 h3 e1.symm
  have hC := gap_change he hd k2 k4 h2 h4 e2.symm
  unfold discrepancy
  linarith

theorem discrepancy_end {D : Op ι} (hd : 0 ≤ D) (X : Views ι)
    (hx : ‖X.x‖ ≤ 1) (hv : ‖X.v‖ ≤ 1) (hc : Commute X.x X.v) : discrepancy D X ≤ 0 := by
  have h1 := gap_triangle hd (X.x*X.y) (X.x*X.v) (X.v*X.u)
  have h2 := gap_left hd hx X.y X.v
  have h3 := gap_left hd hv X.x X.u
  rw [hc.eq] at h1 h2
  unfold discrepancy
  linarith

theorem discrepancy_start {D : Op ι} (hd : 0 ≤ D) {A B : Op ι} {X : Views ι} {b : ℝ}
    (hs : forcedNear D X (repeatView A B) b) :
    stateCost D (bracket A B) ≤ discrepancy D X + 6*b := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs
  dsimp only [repeatView] at *
  rw [gap_flip _ X.u] at h3
  rw [gap_flip _ X.v] at h4
  rw [gap_flip _ (X.x*X.y)] at h5
  change gapCost D (A*B) (B*A) ≤ _
  unfold discrepancy
  linarith [gap_triangle hd X.x A X.u,gap_triangle hd X.y B X.v,
    gap_triangle hd (A*B) (X.x*X.y) (B*A),gap_triangle hd (X.x*X.y) (X.v*X.u) (B*A)]

theorem transport_orders (n : ℕ) (D : ℕ → Op ι) (X : ℕ → Views ι) (A B : Op ι)
    {b : ℝ} (hd : ∀ i, i ≤ n → 0 ≤ D i) (hi : forcedNear (D 0) (X 0) (repeatView A B) b)
    (hs : ∀ i, i < n → comparisonStep (D i) (X i) (D (i+1)) (X (i+1)) b)
    (hx : ‖(X n).x‖ ≤ 1) (hv : ‖(X n).v‖ ≤ 1) (hc : Commute (X n).x (X n).v) :
    stateCost (D 0) (bracket A B) ≤ 6*(1+4*(n:ℝ))*b := by
  have h (i : ℕ) (h' : i ≤ n) : discrepancy (D 0) (X 0) ≤
      discrepancy (D i) (X i) + 24*(i:ℝ)*b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := discrepancy_step (hd i (by omega)) (hd (i+1) h') (hs i h')
      push_cast
      linarith [ih (by omega)]
  linarith [discrepancy_start (hd 0 (by omega)) hi,h n le_rfl,discrepancy_end (hd n le_rfl) _ hx hv hc]


end TwoD.B
