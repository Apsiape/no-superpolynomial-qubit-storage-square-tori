import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def selectRows (f : ι → κ) : Matrix ι κ ℂ := Matrix.of fun i j => if f i = j then 1 else 0

theorem compress_rows (f g : ι → κ) (X : Op κ) :
    selectRows f * X * (selectRows g)ᴴ = X.submatrix f g := by
  ext i j
  simp [selectRows,Matrix.mul_apply]

def rowSum (p : υ → ι → κ) (X : Op κ) :=
  (∑ a, selectRows (p a)) * X * (∑ a, selectRows (p a))ᴴ

theorem rowSum_apply (p : υ → ι → κ) (X : Op κ) (i j : ι) :
    rowSum p X i j = ∑ a, ∑ b, X (p a i) (p b j) := by
  simp only [rowSum,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,compress_rows,
    Matrix.sum_apply,submatrix_apply]
  exact Finset.sum_comm

theorem rowSum_pos (p : υ → ι → κ) {X : Op κ} (h : X.PosSemidef) :
    (rowSum p X).PosSemidef := h.mul_mul_conjTranspose_same _

theorem insertion_entry (A : Op ι) (B : Op (ι × κ)) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (Matrix.of fun i j : κ => ∑ u, ∑ v, A v u * B (u,i) (v,j)).PosSemidef := by
  have h := rowSum_pos (fun u => fun i : κ => (u,(u,i))) (ha.transpose.kronecker hb)
  convert! h using 1
  ext i j
  simp [rowSum_apply]

def link (A : Op (υ × τ)) (B : Op (υ × κ)) : Op (κ × τ) :=
  Matrix.of fun i j => ∑ u, ∑ v, A (v,j.2) (u,i.2) * B (u,i.1) (v,j.1)

theorem link_entry (A : Op (υ × τ)) (B : Op (υ × κ)) (i j : κ) (a b : τ) :
    link A B (i,a) (j,b) = ∑ u, ∑ v, A (v,b) (u,a)*B (u,i) (v,j) := rfl

theorem link_pos {A : Op (υ × τ)} {B : Op (υ × κ)}
    (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ link A B := by
  have h := rowSum_pos (fun u => fun i : κ × τ => ((u,i.2),(u,i.1)))
    ((nonneg_iff_posSemidef.mp ha).transpose.kronecker (nonneg_iff_posSemidef.mp hb))
  apply nonneg_iff_posSemidef.mpr
  convert! h using 1
  ext i j
  simp [link,rowSum_apply]

theorem link_sub_left (A A' : Op (υ × τ)) (B : Op (υ × κ)) :
    link (A-A') B = link A B - link A' B := by
  ext i j
  simp [link,sub_mul,Finset.sum_sub_distrib]

theorem link_sub_right (A : Op (υ × τ)) (B B' : Op (υ × κ)) :
    link A (B-B') = link A B - link A B' := by
  ext i j
  simp [link,mul_sub,Finset.sum_sub_distrib]

theorem link_mono_left {A A' : Op (υ × τ)} {B : Op (υ × κ)} (h : A ≤ A') (hb : 0 ≤ B) :
    link A B ≤ link A' B := by
  rw [← sub_nonneg,← link_sub_left]
  exact link_pos (sub_nonneg.mpr h) hb

theorem link_mono_right {A : Op (υ × τ)} {B B' : Op (υ × κ)} (ha : 0 ≤ A) (h : B ≤ B') :
    link A B ≤ link A B' := by
  rw [← sub_nonneg,← link_sub_right]
  exact link_pos ha (sub_nonneg.mpr h)

theorem link_scale_left (A : Op (υ × τ)) (B : Op (υ × κ)) (r : ℝ) :
    link (r • A) B = r • link A B := by
  ext i j
  simp [link,mul_assoc,Finset.smul_sum]

theorem link_scale_right (A : Op (υ × τ)) (B : Op (υ × κ)) (r : ℝ) :
    link A (r • B) = r • link A B := by
  ext i j
  simp [link,mul_left_comm,Finset.smul_sum]

theorem link_identity :
    link (1 : Op (υ × τ)) (1 : Op (υ × κ)) = (Fintype.card υ:ℝ) • (1 : Op (κ × τ)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hi : i = j <;> by_cases hj : a = b <;>
    simp [link,Matrix.one_apply,hi,hj,Ne.symm,ite_and]


end TwoD.B
