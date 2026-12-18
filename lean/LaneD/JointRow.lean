import LaneD.RetainedTrace
import LaneD.OnSites
import LaneJ.Slots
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

def drawRef (b : Bool) (s : Finset (Torus L)) (X : Op (Config e × κ)) :=
  amplify (install e b s) X

theorem drawRef_mul (b : Bool) (s : Finset (Torus L)) (X Y : Op (Config e × κ)) :
    drawRef b s (X*Y) = drawRef b s X * drawRef b s Y := by
  apply block_ext
  intro i j
  unfold drawRef
  simp only [block_amplify,block_product,map_sum,map_mul]

theorem drawRef_adj (b : Bool) (s : Finset (Torus L)) (X : Op (Config e × κ)) :
    drawRef b s Xᴴ = (drawRef b s X)ᴴ := by
  apply block_ext
  intro i j
  exact drawn_adj b s (block X j i)

theorem drawRef_one (b : Bool) (s : Finset (Torus L)) :
    drawRef (κ := κ) (e := e) b s 1 = 1 := by
  apply block_ext
  intro i j
  have hb {τ : Type} [Fintype τ] [DecidableEq τ] :
      block (1 : Op (τ × κ)) i j = if i = j then 1 else 0 := by
    ext u v
    by_cases h : i = j <;> simp [TwoD.A.block,Matrix.one_apply,h]
  simp only [drawRef,block_amplify,hb]
  split <;> simp

theorem drawRef_same {s t v : Finset (Torus L)} {b c : Bool}
    (h : ∀ x ∈ t, route b s x = route c v x)
    {X : Op (Config e × κ)} (hx : OnSites t X) : drawRef b s X = drawRef c v X :=
  block_ext fun i j => drawn_congr h (hx i j)

def jointCell (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (δ : ℝ) (A : Table e n)
    (E : Op (Config e × κ)) (j : JointIdx n) :=
  amp (drawRef false ∅ E) (liftR κ ((putDisplay g f hn δ A).state Finset.univ j))

theorem cell_psd (hr : Realized g f hn δ A) (E : Op (Config e × κ)) (j : JointIdx n) :
    (jointCell g f hn δ A E j).PosSemidef :=
  ((display_positive hr _ _).kronecker (Matrix.PosSemidef.one (n := κ))).mul_mul_conjTranspose_same _

theorem joint_row (hr : Realized g f hn δ A) (b : Bool) (r : RecordVec n)
    {E T : Op (Config e × κ)} (he : OnSites (interiors g)ᶜ E)
    (ht : OnSites (survives g b (patternAt hn Finset.univ r)) T) :
    trace ((∑ u, jointCell g f hn δ A E (pairIdx b r u)) * drawRef b (interiors g) T) =
      trace ((law δ r • amp E (liftR κ f.ω)) * T) := by
  have hz : OnSites (retainedAll g b (patternAt hn Finset.univ r)) (Eᴴ * T * E) :=
    ((he.adj.mono Finset.subset_union_right).mul (ht.mono Finset.subset_union_left)).mul
      (he.mono Finset.subset_union_right)
  have hs : drawRef false ∅ E = drawRef b (interiors g) E :=
    drawRef_same (fun x hx => by simp [route,Finset.mem_compl.mp hx]) he
  have hsum : ∑ u, jointCell g f hn δ A E (pairIdx b r u) =
      amp (drawRef b (interiors g) E) (liftR κ (unscaledRow g f hn δ A b r)) := by
    simp only [jointCell,amp,hs,unscaledRow,liftR,kron_sum_left,Matrix.mul_sum,Matrix.sum_mul]
  have hsc : law δ r • amp E (liftR κ f.ω) = amp E (liftR κ (law δ r • f.ω)) := by
    rw [amp,amp,liftR,liftR,smul_kronecker,mul_smul_comm,smul_mul_assoc]
  have hp {τ : Type} [Fintype τ] [DecidableEq τ] (X Y D : Op τ) :
      trace (amp X Y * D) = trace (Y * (Xᴴ * D * X)) := by
    rw [amp,mul_assoc,mul_assoc,trace_mul_comm X,mul_assoc]
  rw [hsum,hsc,hp,hp,← drawRef_adj,← drawRef_mul,← drawRef_mul,drawRef,
    trace_lift_amp,trace_lift_blocks]
  apply Finset.sum_congr rfl
  intro i _
  have hu := retained_trace hr b r (hz i i)
  rw [moved_all] at hu
  exact hu

end TwoD.D
