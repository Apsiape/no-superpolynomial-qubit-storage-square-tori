import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def trFirst (A : Op (ι × κ)) : Op κ := Matrix.of fun i j => ∑ a, A (a,i) (a,j)

theorem trFirst_eq (A : Op (ι × κ)) : trFirst A = trOut (A.submatrix Prod.swap Prod.swap) := rfl

theorem trOut_mono {X Y : Op (ι × κ)} (h : X ≤ Y) : trOut X ≤ trOut Y := by
  have he (Z : Op (ι × κ)) : trOut Z = pull (basisInsert (κ := κ) ι) Z := by
    have h := column_pull (1 : Op (ι × κ)) Z
    have hi : colFamily (1 : Op (ι × κ)) = basisInsert ι := by
      funext a
      rw [← insert_columns,Matrix.one_mul]
    simpa only [hi,conjTranspose_one,one_mul,mul_one] using h
  rw [he,he]
  exact pull_mono _ h

theorem trOut_pos {X : Op (ι × κ)} (h : 0 ≤ X) : 0 ≤ trOut X := by
  have he : trOut (0 : Op (ι × κ)) = 0 := by ext; simp [trOut]
  exact he.ge.trans (trOut_mono h)

theorem trFirst_mono {X Y : Op (ι × κ)} (h : X ≤ Y) : trFirst X ≤ trFirst Y := by
  rw [trFirst_eq,trFirst_eq]
  apply trOut_mono
  rw [Matrix.le_iff] at *
  exact h.submatrix _

theorem trOut_smul (r : ℝ) (X : Op (ι × κ)) :
    trOut (r • X) = r • trOut X := by
  ext i j
  simp [trOut,Finset.smul_sum]

theorem trFirst_smul (r : ℝ) (X : Op (ι × κ)) :
    trFirst (r • X) = r • trFirst X := by
  ext i j
  simp [trFirst,Finset.smul_sum]

theorem close_trOut {a : ℝ} {X Y : Op (ι × κ)} (h : Close a X Y) :
    Close a (trOut X) (trOut Y) := by
  simp only [Close,psd_iff] at *
  simpa only [trOut_smul] using And.intro (trOut_mono h.1) (trOut_mono h.2)

theorem close_trFirst {a : ℝ} {X Y : Op (ι × κ)} (h : Close a X Y) :
    Close a (trFirst X) (trFirst Y) := by
  simp only [Close,psd_iff] at *
  simpa only [trFirst_smul] using And.intro (trFirst_mono h.1) (trFirst_mono h.2)

def slice (X : Op (ι × κ)) (a b : κ) : Op ι := Matrix.of fun i j => X (i,a) (j,b)

theorem trFirst_slice (X : Op (ι × κ)) (a b : κ) :
    trFirst X a b = trace (slice X a b) := rfl

theorem slice_lift (X : Op (ι × κ)) (H J : Op ι) (a b : κ) :
    slice (liftR κ H * X * liftR κ J) a b = H * slice X a b * J := by
  ext i j
  simp [liftR,slice,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem slice_amp (X : Op (ι × κ)) (H : Op ι) (a b : κ) :
    slice (amp (liftR κ H) X) a b = amp H (slice X a b) := by
  rw [amp,← lift_adj,slice_lift,amp]

theorem trFirst_amp (X : Op (ι × κ)) (G : Op κ) :
    trFirst (amp ((1:Op ι) ⊗ₖ G) X) = amp G (trFirst X) := by
  have he : (amp ((1:Op ι) ⊗ₖ G) X).submatrix Prod.swap Prod.swap =
      amp (G ⊗ₖ (1:Op ι)) (X.submatrix Prod.swap Prod.swap) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [amp,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
    exact Finset.sum_comm
  rw [trFirst_eq,he,trOut_amp,← trFirst_eq]

def reassoc (X : Op ((ι × κ) × τ)) : Op (ι × (κ × τ)) :=
  X.submatrix (fun i => ((i.1,i.2.1),i.2.2)) (fun i => ((i.1,i.2.1),i.2.2))

theorem reassoc_amp (X : Op ((ι × κ) × τ)) (H : Op ι) (G : Op κ) :
    reassoc (amp (liftR τ (H ⊗ₖ G)) X) =
      amp (H ⊗ₖ liftR τ G) (reassoc X) := by
  simp only [amp,Matrix.mul_assoc]
  ext ⟨i,j,a⟩ ⟨u,v,b⟩
  simp only [reassoc,Matrix.mul_apply,conjTranspose_apply,liftR,kroneckerMap_apply,
    submatrix_apply,Fintype.sum_prod_type,mul_assoc]

theorem amp_kron (X : Op (ι × κ)) (H : Op ι) (G : Op κ) :
    amp (H ⊗ₖ G) X = amp ((1:Op ι) ⊗ₖ G) (amp (liftR κ H) X) := by
  rw [← amp_mul,liftR,← mul_kronecker_mul,one_mul,mul_one]


end TwoD.B
