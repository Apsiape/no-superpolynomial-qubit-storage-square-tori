import LaneX.Collect

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 1000000
variable {a : Axes S} {u k : ℕ} {E : ℝ → ℝ} {X Y : Alg d} {W : ChartTable d} {b : Bool}

def takeSmall (k i : ℕ) (z : Address) := smallBall k (transverse k z.2 z.1) i
def takeFar (k : ℕ) (b : Bool) (i : ℕ) (z : Address) :=
  takeSmall k i z ∧ farRoot k z.2 b z.1
def takeNear (k : ℕ) (b : Bool) (i : ℕ) (z : Address) :=
  takeSmall k i z ∧ ¬farRoot k z.2 b z.1

def farPart (W : ChartTable d) (k : ℕ) (b : Bool) := selectTerms W (takeFar k b)
def nearPart (W : ChartTable d) (k : ℕ) (b : Bool) := selectTerms W (takeNear k b)
def smallPart (W : ChartTable d) (k : ℕ) := selectTerms W (takeSmall k)

def shortPath (W : ChartTable d) (k : ℕ) (b : Bool) (s : Finset S) (t : ℝ) :=
  projectOnto d s (similarity (leftFlow (driveSum (farPart W k b)) t) (driveSum (nearPart W k b) t))

def shortSpin (W : ChartTable d) (k : ℕ) (b : Bool) (s : Finset S) :=
  leftFlow (shortPath W k b s) 1

theorem small_split (W : ChartTable d) (k : ℕ) (b : Bool) :
    driveSum (smallPart W k) =
      fun t => driveSum (farPart W k b) t + driveSum (nearPart W k b) t :=
  select_split W (fun i z => by unfold takeFar takeNear; tauto) (fun _ _ h h' => h'.2 h.2)

theorem skew_select (hw : Skew W) (p : ℕ → Address → Prop) (t : ℝ) :
    (driveSum (selectTerms W p) t)ᴴ = -driveSum (selectTerms W p) t := by
  simp only [driveSum,selectTerms,conjTranspose_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun z hz => ?_
  split
  · exact hw _ hi _ hz _
  · simp

theorem short_cont (hw : Listed a h u k E W) (s : Finset S) (b : Bool) :
    Continuous (shortPath W k b s) := by
  have hh := drive_cont (select_listed hw (takeFar k b))
  have hj := drive_cont (select_listed hw (takeNear k b))
  have hc := relative_cont hh (hj.add hh)
  unfold relativeGen at hc
  simp only [Pi.add_apply,add_sub_cancel_right] at hc
  exact (projectOnto d s).continuous.comp hc

theorem short_skew (hw : Listed a h u k E W) (hs : Skew W) (s : Finset S) (b : Bool) (t : ℝ) :
    (shortPath W k b s t)ᴴ = -shortPath W k b s t := by
  let U := leftFlow (driveSum (farPart W k b)) t
  let X := driveSum (nearPart W k b) t
  have hu : U⁻¹ = Uᴴ := unitary_inv (left_unitary
    (drive_cont (select_listed hw (takeFar k b))) (skew_select hs _) t)
  have hx : Xᴴ = -X := skew_select hs (takeNear k b) t
  change (TwoD.B.averageOut sᶜ (U⁻¹*X*U))ᴴ = -TwoD.B.averageOut sᶜ (U⁻¹*X*U)
  rw [avg_adj,hu,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx,
    neg_mul,mul_neg,← mul_assoc,avg_neg]

theorem small_early (W : ChartTable d) (k : ℕ) :
    endFlow (smallPart W k) = endFlow (farPart W k false) := by
  have he : takeFar k false = takeSmall k := by funext i z; simp [takeFar,farRoot]
  rw [farPart,smallPart,he]

theorem short_early (W : ChartTable d) (k : ℕ) (s : Finset S) :
    shortSpin W k false s = 1 := by
  have hz : ∀ t, shortPath W k false s t = 0 := by
    intro t
    simp [shortPath,nearPart,driveSum,selectTerms,takeNear,farRoot]
  unfold shortSpin
  have hc : Continuous (shortPath W k false s) := by
    rw [show shortPath W k false s = fun _ => 0 from funext hz]
    exact continuous_const
  refine left_unique (f := fun _ => 1) hc rfl ?_ _
  intro t
  rw [hz,zero_mul]
  exact hasDerivAt_const _ _

theorem spin_selected (hw : Listed a h u k E W) (hs : Skew W) (p : ℕ → Address → Prop) :
    rotation (endFlow (selectTerms W p)) :=
  (motion (drive_cont (select_listed hw p)) (skew_select hs p)).unit 1
    (Set.right_mem_Icc.mpr zero_le_one)

def frontRate (E : ℝ → ℝ) := composeRate (growthCost E) (pairCost E)

theorem trunc_compare (hw : Organized a h u k E (edgeTag h u k b) X W)
    (hs : Skew W) (hy : Growth a (pairCost E) Y) (ha : 0 ≤ A)
    (hr : composeRate (growthCost E) (frontRate E) 14 ≤ A) (hb : E (ask A) ≤ B) :
    Comparison a h u k (.truncU b) A B (unitDiff Y X (endFlow (smallPart W k))) := by
  let V := endFlow (smallPart W k)
  have hv : Growth a (growthCost E) V⁻¹ :=
    (end_growth (select_listed hw.list (takeSmall k))).2
  have hu : rotation V := spin_selected hw.list hs (takeSmall k)
  have h₁ := drop_left (w := .truncU b) (p := takeSmall k) hw.list (growth_mul hv hy)
    (fun _ _ z hz hn => ⟨hw.tag z hz,hn⟩) ha hr hb
  rw [hw.eqn] at h₁
  change Comparison _ _ _ _ _ _ _ (similarity (V⁻¹*Y) (V⁻¹*X)) at h₁
  have he : similarity (V⁻¹*Y) (V⁻¹*X) = unitDiff Y X V := by
    rw [similarity_pair hv.unit hy.unit,similarity_apply,similarity_apply,
      ← mul_assoc _ V⁻¹ X,inv_l hv.unit,one_mul,show V⁻¹ = Vᴴ from Matrix.inv_eq_left_inv hu.2]
    rfl
  rw [he] at h₁
  exact h₁

end TwoD.X
