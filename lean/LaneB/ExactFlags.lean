import LaneB.ProjectFlag
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {I : Type} [Fintype I]

def paid (δ p : ℝ) : Option I → ℝ
  | none => δ
  | some _ => (1-δ)*p

def workSide (r : Bool → I → Finset (Torus L)) (s : Finset (Torus L))
    (b : Bool) : Option I → Finset (Torus L)
  | none => sᶜ
  | some i => r b i

theorem outside_sum {p z : ℝ} (hp : (Fintype.card I : ℝ)*p = 1)
    {A : I → I → Alg (doubled e)} {X : Alg e} {s : Finset (Torus L)}
    {r : Bool → I → Finset (Torus L)} (hr : ∀ b i, sᶜ ⊆ r b i)
    (h : ∀ b i T, Supported e (r b i) T →
      boundedRel z (quad (registerSum b A i) (drawn e b s T)) (p*quad X T))
    (T : Alg e) (ht : Supported e sᶜ T) :
    boundedRel z (quad (totalBlock A) (drawn e false s T)) (quad X T) := by
  rw [← rows_total false,quad_sum]
  exact rel_sum hp (fun i => h false i T (supported_mono (hr false i) ht))

theorem test_sum_side {p z : ℝ} (hp : (Fintype.card I : ℝ)*p = 1)
    {A : I → I → Alg (doubled e)} {X T : Alg e} {s : Finset (Torus L)}
    {r : Bool → I → Finset (Torus L)} (hr : ∀ b i, sᶜ ⊆ r b i)
    (ht : Supported e sᶜ T) (b c : Bool) :
    let V := fun i => singleSector b s (r b i) z (p • X) (registerSum b A i)
    quad (∑ i, V i) (drawn e c s T) =
      (1-4*z)*quad X T - flagQ z*quad (totalBlock A) (drawn e false s T) := by
  intro V
  have he : drawn e c s T = drawn e b s T := (drawn_fixed ht c).trans (drawn_fixed ht b).symm
  rw [he,quad_sum]
  have hv (i : I) : quad (V i) (drawn e b s T) =
      (1-4*z)*(p*quad X T) - flagQ z * quad (registerSum b A i) (drawn e b s T) := by
    unfold V
    rw [single_test (supported_mono (hr b i) ht),quad_scale]
  simp_rw [hv]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    ← quad_sum,rows_total,drawn_fixed ht b,drawn_fixed ht false]
  rw [mul_left_comm _ (1-4*z),← mul_assoc (Fintype.card I : ℝ),hp,one_mul]

set_option maxHeartbeats 700000 in
theorem make_flags {p z : ℝ} (hp : (Fintype.card I : ℝ)*p = 1) (hp' : 0 ≤ p)
    (hz : 0 ≤ z) (hz' : z < 1/8)
    {A : I → I → Alg (doubled e)} {X : Alg e} {s : Finset (Torus L)} {v : Finset (Slots L)}
    {r : Bool → I → Finset (Torus L)} (hr : ∀ b i, sᶜ ⊆ r b i)
    (hX : X.PosSemidef) (hs : ∀ b, Supported (doubled e) v (padded b s X))
    (hA : ∀ i j, (A i j).PosSemidef ∧ Supported (doubled e) v (A i j))
    (h : ∀ b i T, Supported e (r b i) T →
      boundedRel z (quad (registerSum b A i) (drawn e b s T)) (p*quad X T)) :
    ∃ B : Option I → Option I → Alg (doubled e),
      (∀ i j, (B i j).PosSemidef ∧ Supported (doubled e) v (B i j)) ∧
      (∀ b i T, Supported e (workSide r s b i) T →
        quad (registerSum b B i) (drawn e b s T) = paid (4*z) p i * quad X T) ∧
      ∀ T, Supported e sᶜ T → quad (totalBlock B) (drawn e false ∅ T) = quad X T := by
  let V := fun b i => singleSector b s (r b i) z (p • X) (registerSum b A i)
  let D := finalSector s z X (totalBlock A)
  let B := bothFlag z A V D
  have hV (b i) : (V b i).PosSemidef ∧ Supported (doubled e) v (V b i) := by
    obtain ⟨hu,hv⟩ := row_pos_support hA b i
    refine single_sector hz hz' (hX.smul hp') ?_ hu hv (t := r b i) ?_
    · have he : padded b s (p • X) = p • padded b s X := by
        unfold padded
        rw [smul_comm p]
        congr 1
        ext u w
        simp only [drawn,of_apply,Matrix.smul_apply]
        split
        · rfl
        · simp
      rw [he]
      exact supported_scale (hs b) _
    · intro T ht
      rw [quad_scale]
      exact h b i T ht
  have hD : D.PosSemidef ∧ Supported (doubled e) v D := by
    obtain ⟨hu,hv⟩ := total_pos_support hA
    exact final_sector hz hz' hX (hs false) hu hv (outside_sum hp hr h)
  have hall (b i T) (ht : Supported e (workSide r s b i) T) :
      quad (registerSum b B i) (drawn e b s T) = paid (4*z) p i * quad X T := by
    cases i with
    | none =>
      change Supported e sᶜ T at ht
      unfold B
      rw [none_row,quad_add,final_test ht,test_sum_side hp hr ht (!b) b (A := A) (X := X) (z := z),paid]
      ring
    | some i =>
      change Supported e (r b i) T at ht
      unfold B V
      rw [some_row,quad_add,single_test ht,quad_scale,quad_scale,paid]
      ring
  refine ⟨B,flag_pos_support hz hz' hA hV hD,hall,?_⟩
  intro T ht
  rw [← drawn_fixed ht false,← rows_total false,quad_sum,Fintype.sum_option]
  have hE (i : I) : quad (registerSum false B (some i)) (drawn e false s T) =
      (1-4*z)*p * quad X T :=
    hall false (some i) T (supported_mono (hr _ _) ht)
  rw [hall false none T ht,paid]
  simp_rw [hE]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc (Fintype.card I : ℝ),
    mul_left_comm (Fintype.card I : ℝ),hp]
  ring


end TwoD.B
