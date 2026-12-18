import LaneD.VolumeCost
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A TwoD.B

def IsState (X : Op ι) := X.PosSemidef ∧ trace X = 1

/-- Trace distance convention without the factor 1/2. -/
def Within (δ : ℝ) (X Y : Op ι) :=
  ∀ Z, HC Z → |mass ((X-Y)*Z)| ≤ δ

theorem within_iff {δ : ℝ} {X Y : Op ι} (hd : (X-Y).IsHermitian) :
    Within δ X Y ↔ hermTraceNorm hd ≤ δ := by
  constructor
  · intro h
    obtain ⟨Z,hz,he⟩ := hermTrace_witness hd
    exact he ▸ (le_abs_self _).trans (h Z hz)
  · exact fun h Z hz => (hermTrace_le hd hz.2).trans h

theorem within_add {X Y Z : Op ι} {δ ε : ℝ} (h : Within δ X Y) (k : Within ε Y Z) :
    Within (δ+ε) X Z := by
  intro W hw
  rw [← sub_add_sub_cancel X Y Z,add_mul,mass,trace_add,Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add (h W hw) (k W hw))

theorem within_symm {X Y : Op ι} {δ : ℝ} (h : Within δ X Y) :
    Within δ Y X := by
  intro W hw
  rw [← neg_sub X,neg_mul,mass,trace_neg,Complex.neg_re,abs_neg]
  exact h W hw

theorem within_mono {X Y : Op ι} {δ ε : ℝ} (h : Within δ X Y) (hle : δ ≤ ε) :
    Within ε X Y := fun W hw => (h W hw).trans hle

theorem block_ext {X Y : Op (ι × κ)} (h : ∀ i j, block X i j = block Y i j) : X = Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrArg (fun M : Op ι => M a b) (h i j)

theorem trace_block (X : Op (ι × κ)) : trace X = ∑ i, trace (block X i i) := by
  simp only [trace,diag_apply,block,of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem block_product (X Y : Op (ι × κ)) (i j : κ) :
    block (X*Y) i j = ∑ a, block X i a * block Y a j := by
  ext m n
  simp only [block,of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_blocks (X Y : Op (ι × κ)) :
    trace (X*Y) = ∑ i, ∑ j, trace (block X i j * block Y j i) := by
  simp only [trace_block (X*Y),block_product,trace_sum]

theorem amplify_trace {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Op ι → Op τ} (h : ∀ X, trace (T X) = trace X) (Y : Op (ι × κ)) :
    trace (amplify T Y) = trace Y := by
  rw [trace_block,trace_block Y]
  exact Finset.sum_congr rfl fun i _ => h (block Y i i)

theorem block_amplify {τ : Type} (f : Op ι → Op τ) (X : Op (ι × κ)) (i j : κ) :
    block (amplify f X) i j = f (block X i j) := rfl

theorem amplify_dual {τ : Type} [Fintype τ] [DecidableEq τ]
    {T : Op ι → Op τ} {M : Op τ → Op ι}
    (h : ∀ A B, trace (T A * B) = trace (A * M B)) (X : Op (ι × κ)) (Y : Op (τ × κ)) :
    trace (amplify T X * Y) = trace (X * amplify M Y) := by
  rw [trace_blocks,trace_blocks X]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h (block X i j) (block Y j i)

theorem amplify_comp {τ υ : Type} (f : Op ι → Op τ) (g : Op τ → Op υ) (X : Op (ι × κ)) :
    amplify g (amplify f X) = amplify (g ∘ f) X := rfl

def ampEval (X : Op (ι × κ)) : SuperC ι →L[ℂ] Op (ι × κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T => amplify T X
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def ampMap (κ : Type) [Fintype κ] [DecidableEq κ] (T : SuperC ι) : SuperC (ι × κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := amplify T
    map_add' := by
      intro X Y
      exact block_ext fun i j => map_add T (block X i j) (block Y i j)
    map_smul' := by
      intro c X
      exact block_ext fun i j => map_smul T c (block X i j) }

theorem ampMap_apply (T : SuperC ι) (X : Op (ι × κ)) :
    ampMap κ T X = amplify T X := rfl

theorem amp_lift (T : SuperC ι) (X : Op ι) :
    amplify T (liftR κ X) = liftR κ (T X) := by
  have hb (Y : Op ι) (i j : κ) : block (liftR κ Y) i j = (1 : Op κ) i j • Y := by
    ext a b
    simp only [block,of_apply,liftR,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  exact block_ext fun i j => by rw [block_amplify,hb,hb,map_smul]

theorem thermal_stationary {T : SuperC ι} {H : Op ι} {β : ℝ}
    (ht : T (gibbs β H) = gibbs β H) :
    amplify T (thermalJoint κ β H) = thermalJoint κ β H := by
  change (ampMap κ T).restrictScalars ℝ _ = _
  rw [thermalJoint,map_smul]
  change _ • amplify T (liftR κ (gibbs β H)) = _
  rw [amp_lift,ht]

theorem thermal_pd [Nonempty ι] [Nonempty κ] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    (thermalJoint κ β H).PosDef := by
  rw [thermalJoint_eq]
  exact gibbs_pd (lift_herm (hh.smul (show IsSelfAdjoint β by simp [IsSelfAdjoint]))) _

theorem thermal_state [Nonempty ι] [Nonempty κ] {H : Op ι} (hh : H.IsHermitian) (β : ℝ) :
    IsState (thermalJoint κ β H) := by
  refine ⟨(thermal_pd hh β).posSemidef,?_⟩
  rw [thermalJoint_eq]
  exact trace_gibbs (lift_herm (hh.smul (show IsSelfAdjoint β by simp [IsSelfAdjoint]))) _

end TwoD.D
