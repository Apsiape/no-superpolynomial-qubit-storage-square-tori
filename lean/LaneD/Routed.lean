import LaneD.SplitSheets
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}
variable {δ : ℝ} {A : Table e n}

abbrev PairState (ι κ : Type) := Op ((ι × ι) × κ)

structure Routed (g : Mesh L n h) (hn : 100 ∣ n) (δ : ℝ) (ω : Op (Config e × κ))
    (P : JointIdx n → PairState (Config e) κ) : Prop where
  lo : 0 ≤ δ
  hi : δ ≤ 1
  pos : ∀ j, (P j).PosSemidef
  marginal : ∀ b r T, OnSites (survives g b (patternAt hn Finset.univ r)) T →
    trace ((∑ t, P (pairIdx b r t)) * readLeg b T) = trace ((law δ r • ω) * T)

def recordPairs (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ)
    (A : Table e n) (E : Op (Config e × κ)) (j : JointIdx n) :=
  inBasis ((splitSheets g e).prodCongr (Equiv.refl κ)).symm (jointCell g f hn δ A E j)

theorem record_pairs (hr : Realized g f hn δ A) {E : Op (Config e × κ)}
    (he : OnSites (interiors g)ᶜ E) :
    Routed g hn δ (amp E (liftR κ f.ω)) (recordPairs g f hn δ A E) := by
  refine ⟨hr.nonneg,hr.upper,fun j => (cell_psd hr E j).submatrix _,?_⟩
  intro b r T ht
  unfold recordPairs
  rw [← inBasis_sum,basis_dual,Equiv.symm_symm,split_read ht]
  exact joint_row hr b r he ht

theorem read_one (b : Bool) : readLeg (ι := ι) (κ := κ) b 1 = 1 := by
  apply block_ext
  intro i j
  have hb {τ : Type} [Fintype τ] [DecidableEq τ] :
      block (1 : Op (τ × κ)) i j = if i = j then 1 else 0 := by
    ext u v
    by_cases h : i = j <;> simp [TwoD.A.block,Matrix.one_apply,h]
  simp only [readLeg,block_amplify,hb,leg]
  split <;> split <;> simp [external_one,liftR]

variable {ω : Op (Config e × κ)} {P : JointIdx n → PairState (Config e) κ}

theorem record_mass (hp : Routed g hn δ ω P) (hw : IsState ω) (b : Bool) (r : RecordVec n) :
    trace (∑ t, P (pairIdx b r t)) = (law δ r : ℂ) := by
  have ht := hp.marginal b r 1 (on_one _)
  rwa [read_one,mul_one,mul_one,trace_smul,hw.2,Complex.real_smul,mul_one] at ht

theorem record_normalized (hp : Routed g hn δ ω P) (hw : IsState ω) :
    IsState (∑ j, P j) := by
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => (hp.pos j).nonneg),?_⟩
  rw [Fintype.sum_prod_type,trace_sum]
  exact (Finset.sum_congr rfl (fun r _ => record_mass hp hw false r)).trans
    (by rw [← Complex.ofReal_sum,law_sum,Complex.ofReal_one])

end TwoD.D
