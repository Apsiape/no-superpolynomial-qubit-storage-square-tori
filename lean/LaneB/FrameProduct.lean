import LaneB.FrameOrder
import LaneB.PayLoss
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

variable {U : Matrix.unitaryGroup (Config e) ℂ} {K H P D : Alg e}
    {R : Torus n → Alg e} {J : Torus n → Finset (Torus L)}

theorem gram_word {I : Type} {w : I → Finset S} {T : I → Alg d} {l : List I}
    (hd : l.Pairwise fun i j => Disjoint (w i) (w j))
    (hs : ∀ i, Supported d (w i) (T i)) :
    zGram (l.map T).prod = (l.map (fun i => zGram (T i))).prod := by
  induction l with
  | nil => simp [zGram]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hd
    have hh := word_support l (w := w) (U := T) (fun j _ => hs j)
    have hc := (supported_prod _ _ _ _ (supported_adjoint (hs i))
      (block_mul_support hh (supported_adjoint hh))).2 (footprint_sep hi)
    change Commute (T i)ᴴ (zGram (l.map T).prod) at hc
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← ih hl,
      show zGram (T i) = T i * (T i)ᴴ from rfl,mul_assoc,hc.eq]
    simp only [zGram,conjTranspose_mul,mul_assoc]

def cutFrame (U : Matrix.unitaryGroup (Config e) ℂ) (K H P D : Alg e)
    (R : Torus n → Alg e) (J : Torus n → Finset (Torus L)) : TwoD.J.Frame e n where
  basis := U
  per := P
  trunc := D
  ringSet := J
  patch := fun i => zGram (R i)
  K := (Real.sqrt ((mass (zGram (K*H*D)))⁻¹)) • K
  ω := (mass (zGram (K*H*D)))⁻¹ • zGram (K*H*D)

theorem amp_real {x : ℝ} (hx : 0 ≤ x) (K A : Op ι) :
    amp (Real.sqrt x • K) A = x • amp K A := by
  rw [amp,amp,conjTranspose_smul,star_trivial,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    Real.mul_self_sqrt hx]

theorem frame_product (hd : ∀ i j, i ≠ j → Disjoint (vertex g i ∪ J i) (vertex g j ∪ J j))
    (hs : ∀ i, Supported e (vertex g i ∪ J i) (R i))
    (hr : H*D = (Finset.univ.toList.map R).prod)
    (hm : 0 < mass (zGram (K*H*D))) :
    let f := cutFrame U K H P D R J
    f.ω = f.K * (Finset.univ.toList.map f.patch).prod * f.Kᴴ := by
  have hl := (Finset.nodup_toList (Finset.univ : Finset (Torus n))).pairwise_of_forall_ne
    (fun i _ j _ => hd i j)
  have hh := gram_word hl hs
  change _ = amp _ (Finset.univ.toList.map (fun i => zGram (R i))).prod
  dsimp only [cutFrame]
  rw [amp_real (inv_pos.mpr hm).le,← hh,← hr]
  simp only [amp,zGram,conjTranspose_mul,mul_assoc]


end TwoD.B
