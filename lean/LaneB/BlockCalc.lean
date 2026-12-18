import LaneB.Reroute
import LaneB.ExtendTests
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem block_mul_support {s : Finset S} {A B : Alg d} (ha : Supported d s A) (hb : Supported d s B) :
    Supported d s (A*B) := by simpa using (supported_prod _ _ _ _ ha hb).1

def readTest (F K T : Op ι) := F*Kᴴ*(Tᴴ*T)*K

theorem readTest_support {s : Finset S} {F K T : Alg d} (hf : Supported d s F)
    (hk : Supported d s K) (ht : Supported d s T) : Supported d s (readTest F K T) :=
  block_mul_support (block_mul_support (block_mul_support hf (supported_adjoint hk))
    (block_mul_support (supported_adjoint ht) ht)) hk

theorem test_value (X F K T : Op ι) : quad (amp K (X*F)) T = (trace (X*readTest F K T)).re := by
  rw [quad,amp,readTest]
  simp only [mul_assoc]
  rw [trace_mul_comm K]
  simp only [mul_assoc]

theorem reroute_read {s : Finset (Torus L)} {F K : Alg (doubled e)}
    (hf : Supported (doubled e) (layers s)ᶜ F) (hk : Supported (doubled e) (layers s)ᶜ K)
    (T : Alg (doubled e)) (b : Bool) :
    readTest F K (reroute b s T) = reroute b s (readTest F K T) := by
  simp only [readTest,reroute_mul,reroute_adj,reroute_fixed b hf,reroute_fixed b hk]

theorem reroute_pad (s : Finset (Torus L)) (b : Bool) (X : Alg e) :
    padded b s X = reroute b s (padded false ∅ X) := by
  have he : drawn e false ∅ X = drawn e b ∅ X := by
    apply drawn_congr (t := Finset.univ) (by simp [route])
    exact support_iff_miss.mpr (by simp)
  rw [padded,padded,he]
  have h := reroute_drawn (s := s) (u := ∅) (by simp) b X
  rw [Finset.empty_union] at h
  rw [← h]
  rfl

theorem swap_moment {s : Finset (Torus L)} {F K : Alg (doubled e)}
    (hf : Supported (doubled e) (layers s)ᶜ F) (hk : Supported (doubled e) (layers s)ᶜ K)
    (T : Alg (doubled e)) (b : Bool) (X : Alg e) :
    trace (padded b s X * readTest F K (reroute b s T)) =
      trace (padded false ∅ X * readTest F K T) := by
  rw [reroute_read hf hk,reroute_pad,← reroute_mul,reroute_trace]


end TwoD.B
