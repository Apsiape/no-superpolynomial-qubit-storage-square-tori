import LaneB.ModRelative
import LaneB.CloseMap
import LaneB.GramGauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem tp_abstract {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {D : Alg d} {X : Op (Config d × κ)} {R : Alg d →L[ℂ] Alg d} {K H j b : ℝ}
    (hr : Splitter w D R K H) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (hj : gauge w (gramError X) ≤ j) (hs : K^2*j ≤ 1/32) (ha : 3*(H*(2*j)) ≤ 1)
    (hd : IsUnit D) {Y : Op (Config d × κ)} (hy : 0 ≤ Y) (hb : 0 ≤ b)
    (h1 : Close b (amp X (liftR κ (zGram D))) Y) :
    let a := 3*(H*(2*j))
    ∃ R : Channel (Config d) (Config d × κ), Close (a+b+a*b) (R.act (zGram D)) Y := by
  obtain ⟨T,hT,_,ht⟩ := correct_gram hw hr hk hh (gramError_herm _) hj hs
  rw [gramError,add_sub_cancel] at hT
  obtain ⟨R,_,h⟩ := channel_corrected hd hy hb hT ht ha h1
  exact ⟨R,h⟩

theorem tp_modular {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {A B Y L : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hl : IsUnit L)
    {v C M u j b : ℝ} {n : ℕ} (hv : 0 ≤ v) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (da : Driven w A v) (db : Driven w B v)
    (dh : Driven w (zLog (dressed B Y)) v) (hf : FreeAt w (zPolar (dressed B Y)))
    (hn : modSpeed A B (zLog (dressed B Y)) v + 1 ≤ 2^n)
    (hr : ∀ E, ‖similarity L E‖ ≤ C*gauge w E)
    (hg : EchoGrowth A B Y L M u)
    {X Z : Op (Config d × κ)} (hj : gauge w (gramError X) ≤ j)
    (hs : (splitCost n v)^2*j ≤ 1/32) (ha' : 3*(relativeCost M C u v*(2*j)) ≤ 1)
    (hz : 0 ≤ Z) (hb' : 0 ≤ b)
    (h1 : Close b (amp X (liftR κ (zGram (boltz (1/2) A * (Y*L))))) Z) :
    let a := 3*(relativeCost M C u v*(2*j))
    ∃ R : Channel (Config d) (Config d × κ),
      Close (a+b+a*b) (R.act (zGram (boltz (1/2) A * (Y*L)))) Z := by
  have hh : 0 ≤ relativeCost M C u v := by unfold relativeCost gaussFactor; positivity
  exact tp_abstract hw (mod_splitter hw ha hb hy hl hv hc hm da db dh hf hn hr hg)
    (splitCost_one _ _) hh hj hs ha' ((boltz_pd ha _).isUnit.mul (hy.mul hl)) hz hb' h1


end TwoD.B
