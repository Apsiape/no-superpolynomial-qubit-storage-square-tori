import LaneD.GateMasks
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

theorem idle_integral {P : Finset S} {A V B : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hs : Supported d P A)
    (hv : Supported d P V) (ho : Supported d Pᶜ B) (hy : |y| ≤ 1/2) :
    cutIntegral y (A+B) V = cutIntegral y A V := by
  have he (t : ℝ) : ‖evolve A V t - evolve (A+B) V t‖ ≤ 0*Real.exp ((|(0:ℝ)|+1)*|t|) := by
    apply distant_change (ha.add hb) le_rfl
    intro u
    have hl := support_pair (support_pair (supported_wave hs u) hv) (supported_wave hs (-u))
    have hc : Commute B (evolve A V u) := (supported_prod _ _ _ _ ho hl).2 disjoint_compl_left
    rw [show A-(A+B) = -B by abel,bracket,neg_mul,mul_neg,hc.eq,sub_self,norm_zero,zero_mul]
  have hh := cut_difference ha (ha.add hb) hy le_rfl he
  rw [zero_mul] at hh
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm

theorem idle_flows {P : Finset S} {A V B : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hv : V.IsHermitian) (hs : Supported d P A)
    (hl : Supported d P V) (ho : Supported d Pᶜ B) :
    spin (A+B) V = spin A V ∧ restore (A+B) V = restore A V := by
  have hg (t y : ℝ) (hy : |y| ≤ 1/2) :
      cutIntegral y (A+B+t • V) V = cutIntegral y (A+t • V) V := by
    rw [add_right_comm]
    exact idle_integral (segment_herm ha hv _) hb (sup_add hs (sup_smul _ hl)) hl ho hy
  have h1 : genA (A+B) V = genA A V := by
    funext t
    rw [genA,genA,generator_A (segment_herm (ha.add hb) hv _),generator_A (segment_herm ha hv _),
      hg _ _ (by norm_num)]
  have h2 : genB (A+B) V = genB A V := by
    funext t
    rw [genB,genB,generator_B (segment_herm (ha.add hb) hv _),generator_B (segment_herm ha hv _),
      hg _ _ (by norm_num)]
  unfold spin restore filterPath
  rw [h1,h2]
  exact ⟨rfl,rfl⟩

theorem cutF_restore (F : Interaction d) (β : ℝ) (a c : Fin F.count → Bool) :
    cutF β F a c = restore (cutBase β F a) (restored β F a c) := by
  have hk (a : Fin F.count → Bool) : (cutBase β F a).IsHermitian :=
    A.scaled_herm (energy_hermitian _) _
  exact reflect_flow (genB_cont (hk a) ((hk c).sub (hk a))) _

end TwoD.D
