import LaneD.RotatedHalf
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

theorem inert_left (H : Op ι) : leftFlow (genA H 0) 1 = 1 := by
  have hg (s) : genA H 0 s = 0 := by
    unfold genA adCalc
    split_ifs <;> simp [show (Matrix.of fun _ _ : ι => (0:ℂ)) = 0 from rfl]
  have hd (t) : HasDerivAt (leftFlow (genA H 0)) 0 t := by
    have hc : Continuous (genA H 0) := by rw [show genA H 0 = fun _ => 0 from funext hg];exact continuous_const
    simpa only [hg t,zero_mul] using left_deriv hc t
  rw [at_zero_of_const hd 1,left_zero]

theorem one_restore (H : Interaction d) (β : ℝ) (a : Fin H.count → Bool) :
    pairU β H a (allIn H) = leftFlow (genA (cutBase β H a) (β • energy H - cutBase β H a)) 1 := by
  rw [pairU,cutU,cutU,restored,restored,allIn_base,sub_self,inert_left,one_mul]

def maskTwo (H : Interaction d) (u v : Finset S) (i : Fin H.count) :=
  retainSide H u i && retainSide H v i

theorem divided_two (H : Interaction d) (u v : Finset S) :
    Divides (prune H (maskTwo H u v)) v := by
  intro i hi
  have hh := (Bool.and_eq_true _ _).mp (prune_nonzero H (maskTwo H u v) i hi).2
  simpa only [retainSide,decide_eq_true_eq,breaksSet,not_not] using! hh.2

theorem both_cut (H : Interaction d) (u v : Finset S) :
    CutSet H (cutIndices H u ∪ cutIndices H v) (maskTwo H u v) (allIn H) := by
  intro i hi
  simp only [Finset.mem_union,cutIndices,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hi
  exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hi.1,decide_eq_true hi.2⟩,rfl⟩

theorem both_energy (H : Interaction d) (u v : Finset S) (β : ℝ) :
    cutBase β H (maskTwo H u v) = energy (parted (parted (scaled H β) u) v) := by
  rw [cutBase,energy,energy,Finset.smul_sum]
  change ∑ i : Fin H.count, β • (factorAt (maskTwo H u v i) • H.term i) =
    ∑ i : Fin H.count, factorAt (retainSide H v i) • (factorAt (retainSide H u i) • (β • H.term i))
  apply Finset.sum_congr rfl
  intro i _
  unfold maskTwo
  cases retainSide H u i <;> cases retainSide H v i <;> simp [factorAt]

end TwoD.D
