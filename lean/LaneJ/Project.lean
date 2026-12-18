import LaneJ.Twirl
import LaneJ.Flags

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

theorem sup_one (d : Sites S) (s : Finset S) : Supported d s 1 :=
  support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _

theorem sup_zero (d : Sites S) (s : Finset S) : Supported d s 0 :=
  support_iff_miss.mpr fun _ _ _ _ => Commute.zero_left _

theorem sup_add (ha : Supported d s A) (hb : Supported d s B) : Supported d s (A+B) :=
  support_iff_miss.mpr fun x hx i j =>
    (support_iff_miss.mp ha x hx i j).add_left (support_iff_miss.mp hb x hx i j)

theorem sup_sub (ha : Supported d s A) (hb : Supported d s B) : Supported d s (A-B) :=
  support_iff_miss.mpr fun x hx i j =>
    (support_iff_miss.mp ha x hx i j).sub_left (support_iff_miss.mp hb x hx i j)

theorem sup_smul (c : ℝ) (ha : Supported d s A) : Supported d s (c • A) :=
  support_iff_miss.mpr fun x hx i j => (support_iff_miss.mp ha x hx i j).smul_left _

theorem sup_mul (ha : Supported d s A) (hb : Supported d s B) : Supported d s (A*B) :=
  support_iff_miss.mpr fun x hx i j =>
    (support_iff_miss.mp ha x hx i j).mul_left (support_iff_miss.mp hb x hx i j)

theorem sup_star (ha : Supported d s A) : Supported d s Aᴴ := by
  obtain ⟨M,rfl⟩ := ha
  exact ⟨Mᴴ,by rw [embed_adj]⟩

theorem sep_mul (hd : Disjoint s t) (ha : Supported d s A) (hb : Supported d t B)
    (pa : 0 ≤ A) (pb : 0 ≤ B) : 0 ≤ A*B :=
  ((supported_prod _ _ _ _ ha hb).2 hd).mul_nonneg pa pb

theorem sep_right (hd : Disjoint s t) (ha : Supported d s A) (hb : Supported d s B)
    (hx : Supported d t X) (px : 0 ≤ X) (hab : A ≤ B) : A*X ≤ B*X := by
  rw [← sub_nonneg,← sub_mul]
  exact sep_mul hd (sup_sub hb ha) hx (sub_nonneg.mpr hab) px

theorem sep_left (hd : Disjoint s t) (ha : Supported d s A) (hx : Supported d t X)
    (hy : Supported d t Y) (pa : 0 ≤ A) (hxy : X ≤ Y) : A*X ≤ A*Y := by
  rw [← sub_nonneg,← mul_sub]
  exact sep_mul hd ha (sup_sub hy hx) pa (sub_nonneg.mpr hxy)

def keep (d : Sites S) (s : Finset S) : Alg d →ₗ[ℝ] Alg d where
  toFun := averageOut sᶜ
  map_add' X Y := by
    generalize sᶜ = u
    induction u using Finset.induction_on with
    | empty => simp only [avg_empty]
    | @insert x u hx ih =>
      simp only [avg_insert hx,ih,twirl,mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  map_smul' c X := by
    generalize sᶜ = u
    induction u using Finset.induction_on with
    | empty => simp [avg_empty]
    | @insert x u hx ih => simp only [avg_insert hx,ih,twirl_smul,RingHom.id_apply]

theorem keep_pos (d : Sites S) (s : Finset S) : MonotoneMap (keep d s) := by
  intro X hx
  change (averageOut sᶜ X).PosSemidef
  generalize sᶜ = u
  induction u using Finset.induction_on with
  | empty => rwa [avg_empty]
  | @insert x u h ih =>
    rw [avg_insert h,twirl_pull]
    exact Matrix.nonneg_iff_posSemidef.mp (pull_pos _ ih.nonneg)

theorem keep_support (s : Finset S) (A : Alg d) : Supported d s (keep d s A) := by
  change Supported d s (averageOut sᶜ A)
  simpa only [compl_compl] using avg_support sᶜ A

theorem keep_fixed (ha : Supported d s A) : keep d s A = A :=
  avg_fixed (by rwa [compl_compl])

theorem keep_inter (s t : Finset S) (A : Alg d) :
    keep d s (keep d t A) = keep d (s ∩ t) A := by
  simp only [keep,LinearMap.coe_mk,AddHom.coe_mk,avg_union]
  congr 1
  ext; simp

theorem keep_comm (s t : Finset S) (A : Alg d) :
    keep d s (keep d t A) = keep d t (keep d s A) := avg_comm _ _ _

theorem keep_restrict (t : Finset S) (ha : Supported d s A) : Supported d s (keep d t A) := by
  rw [← keep_fixed ha,keep_comm]
  exact keep_support .. 

theorem keep_left (ha : Supported d s A) (X : Alg d) :
    keep d s (A*X) = A * keep d s X := by
  change averageOut sᶜ (A*X) = A * averageOut sᶜ X
  have hs : ∀ x ∈ sᶜ, Miss x A := fun x hx => support_iff_miss.mp ha x (Finset.mem_compl.mp hx)
  clear ha
  generalize sᶜ = u at *
  induction u using Finset.induction_on with
  | empty => simp only [avg_empty]
  | @insert x u hx ih =>
    rw [avg_insert hx,ih (fun y hy => hs _ (Finset.mem_insert_of_mem hy)),
      twirl_left (hs x (Finset.mem_insert_self ..)),avg_insert hx]

theorem keep_right (ha : Supported d s A) (X : Alg d) :
    keep d s (X*A) = keep d s X * A := by
  change averageOut sᶜ (X*A) = averageOut sᶜ X * A
  have hs : ∀ x ∈ sᶜ, Miss x A := fun x hx => support_iff_miss.mp ha x (Finset.mem_compl.mp hx)
  clear ha
  generalize sᶜ = u at *
  induction u using Finset.induction_on with
  | empty => simp only [avg_empty]
  | @insert x u hx ih =>
    rw [avg_insert hx,ih (fun y hy => hs _ (Finset.mem_insert_of_mem hy)),
      twirl_right (hs x (Finset.mem_insert_self ..)),avg_insert hx]

theorem keep_trim (ha : Supported d s A) (hu : s ∩ t = s ∩ u) :
    keep d t A = keep d u A := by
  rw [← keep_fixed ha,keep_inter,keep_inter,Finset.inter_comm t,Finset.inter_comm u,hu]

theorem keep_product (u : Finset S) (hd : Disjoint s t) (ha : Supported d s A)
    (hb : Supported d t B) : keep d u (A*B) = keep d u A * keep d u B := by
  have he : (u ∪ s) ∩ (u ∪ sᶜ) = u := by ext; simp; tauto
  have hb' := supported_mono (show t ⊆ u ∪ sᶜ from fun x hx =>
    Finset.mem_union_right _ (Finset.mem_compl.mpr fun h => Finset.disjoint_left.mp hd h hx)) hb
  have ha' := keep_restrict (u ∪ sᶜ) (supported_mono (Finset.subset_union_right (s₂ := s) (s₁ := u)) ha)
  rw [← show keep d ((u ∪ s) ∩ (u ∪ sᶜ)) (A*B) = keep d u (A*B) by rw [he],
    ← keep_inter,keep_right hb',keep_left ha']
  congr 1
  · apply keep_trim ha
    ext; simp; tauto
  · apply keep_trim hb
    ext x
    have h' : x ∈ s → x ∈ t → False := fun hx hy => Finset.disjoint_left.mp hd hx hy
    simp; tauto

set_option maxHeartbeats 800000 in
theorem trace_twirl (x : S) (A : Alg d) : trace (twirl x A) = trace A := by
  have he : trace (twirl x A) = trace (twirl x 1 * A) := by
    simp only [twirl,smul_mul_assoc,Matrix.sum_mul,trace_smul,trace_sum,mul_one]
    apply congrArg (fun z : ℂ => (d.dim x : ℝ)⁻¹ • z)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [trace_mul_cycle]
  rwa [twirl_one,one_mul] at he

theorem trace_keep (s : Finset S) (A : Alg d) : trace (keep d s A) = trace A := by
  change trace (averageOut sᶜ A) = _
  generalize sᶜ = u
  induction u using Finset.induction_on with
  | empty => rw [avg_empty]
  | @insert x u hx ih => rw [avg_insert hx,trace_twirl,ih]

end TwoD.J
