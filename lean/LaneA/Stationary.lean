import LaneA.Cone
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


theorem floor_markov {p : Floor} {β : ℝ} {H : Alg d} (hh : H.IsHermitian)
    {l : Letters d} {L : Alg d → Alg d} (h : FloorAt p β H l L) : Markov L := by
  obtain ⟨s,M,⟨K,hK,n,J,hM⟩,_,hL⟩ := h.1
  refine ⟨s • H + K,(hh.smul (show IsSelfAdjoint s by simp [IsSelfAdjoint])).add hK,n,J,fun X => ?_⟩
  simp only [hL,hM,bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  rw [smul_comm s Complex.I]
  simp only [smul_sub,smul_add]
  abel

theorem commutes_G (β : ℝ) (H : Op ι) : Commute H (G β H) :=
  (((Commute.refl H).smul_right (-(β/2))).exp_right).smul_right _

theorem stationary_test {p : Floor} {β : ℝ} {H : Alg d} (hh : H.IsHermitian)
    {l : Letters d} {L : Alg d → Alg d} (h : FloorAt p β H l L) (X : Alg d) :
    trace (gibbs β H * L X) = 0 := by
  let := config_ne d
  obtain ⟨s,M,hM,hs,hL⟩ := h.1
  have he := hs 1 X
  simp only [kms, markov_unital hM,conjTranspose_zero,conjTranspose_one,mul_one,
    mul_zero,zero_mul,trace_zero, G_sq hh] at he
  have hg : Commute H (gibbs β H) := by
    rw [← G_sq hh]
    exact (commutes_G β H).mul_right (commutes_G β H)
  rw [hL,mul_add,trace_add,he,add_zero]
  simp only [mul_smul_comm,trace_smul,bracket,mul_sub,trace_sub,← mul_assoc]
  rw [trace_mul_cycle _ X H,hg.eq,sub_self,smul_zero,smul_zero]

theorem stationary (p : Floor) (β : ℝ) (h : Interaction d) (T : Path (Config d))
    (hc : Contact p β (energy h) T) (t : ℝ) (ht : 0 ≤ t) :
    T t (gibbs β (energy h)) = gibbs β (energy h) := by
  obtain ⟨l,L,_,hf,htv⟩ := hc
  have hs : WeakSol L (fun _ => gibbs β (energy h)) := by
    refine ⟨continuousOn_const,fun b _ => ⟨∅,fun u hu _ X => ?_⟩⟩
    rw [stationary_test (energy_hermitian h) (hf u hu.1.le)]
    exact hasDerivAt_const _ _
  exact (weak_eq htv (trajectory htv _) hs ht).mp (by rw [htv.1]; rfl)

end TwoD.A

