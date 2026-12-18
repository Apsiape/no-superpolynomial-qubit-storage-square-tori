import LaneB.CoastScale
import LaneB.RimNormalize
import LaneB.RimAssemble
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : CoastLine s b.span ⌈b.range⌉₊ k}
set_option maxHeartbeats 850000 in
theorem coast_annulus (hf : b.valid F) (p : Coast s b.span ⌈b.range⌉₊ h k)
    {a : ℝ} (u : RimBudget b a k) {C B c : ℝ}
    (hi : Island h b.span s) (hh : 1 ≤ h) (hl : coastFit b.span*h ≤ L)
    (hc : coastMin b.span B ≤ C)
    (he : b.price a k ≤ islandScale C c (TwoD.J.volume L) h) (t : ℝ) :
    ∃ i j : ℕ, Nonempty (Annulus (ι := Fin i) (κ := Fin j) s
      (t • boltz (1/2) (energy F)) h B C c) := by
  obtain ⟨o,ho⟩ := coast_cover hi hh hl
  obtain ⟨i,j,q,hj,hq⟩ := finite_factors e p.right.insideᶜ
  let _ : Nonempty (Fin j) := hj
  obtain ⟨v⟩ := coast_restore hf p u.range u.small (by linarith [u.near])
  obtain ⟨H,A,P,W,hH,hH',hA,g,hcl⟩ := ends_exist hf hq v
  obtain ⟨R⟩ := recover_coast g hq u hH hH' hA
  have hp : 0 ≤ rimState A P W := (Matrix.posSemidef_self_mul_conjTranspose _).nonneg
  have hh' := normalized_state hp hcl (b.err_nn _) u.near t
  have hm := supported_mono Finset.inter_subset_left v.supp
  have hn := supported_mono Finset.inter_subset_right v.supp
  exact ⟨i,j,⟨{
    split := q
    op := R.op
    state := t^2 • rimState A P W
    pos := smul_nonneg (sq_nonneg _) hp
    unitary := v.full
    approx := v.approx
    a := b.gramFee a k
    b := 3*b.bandCost a k
    d := 6*b.err k
    δ := b.err k
    ha := b.gram_nn u.pos _
    hb := mul_nonneg (by norm_num) (b.band_nn u.pos _)
    hd := mul_nonneg (by norm_num) (b.err_nn _)
    gram := R.gram
    restored := scaled_restore R.restored (sq_nonneg t)
    upper := hh'.1
    lower := hh'.2
    rotateError := v.error
    place := fun l => rotation_local v.approx hm (R.place l)
    outside := fun X => rotation_local v.approx hn (supported_mono p.gaps.inside_out (hq.supp X))
    origin := o
    size := coastFit b.span*h
    fits := hl
    covers := ho
    extent := coast_extent hc hh (by unfold TwoD.J.volume; positivity)
    price := he }⟩⟩

theorem coast_annuli (hf : b.valid F) (hk : 0 < k) (hlow : 10*k ≤ h) (hh : h ≤ 11*k)
    {a : ℝ} (u : RimBudget b a k) {C B c q : ℝ}
    (hl : coastFit b.span*h ≤ L) (hc : coastMin b.span B ≤ C) (hp : 0 < c)
    (hq : c ≤ q/11) (he : b.price a k ≤ Real.exp (-q*k)) (t : ℝ) :
    annuli h b.span (t • boltz (1/2) (energy F)) B C c := by
  intro s hs hi
  obtain ⟨p⟩ := coasts_exist hi hs hh hk hlow ⌈b.range⌉₊
  have hL : 1 ≤ L := le_trans (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_pos (by unfold coastFit; omega) (show 0 < h by omega)).ne') hl
  exact coast_annulus hf p u hi (by omega) hl hc
    (he.trans (coast_price hc hp hq hh hL)) t

theorem beta_half (F : Interaction e) (β : ℝ) :
    G β (energy F) =
      (Real.sqrt (partition β (energy F)))⁻¹ • boltz (1/2) (energy (scaled F β)) := by
  rw [G,scaled_energy,boltz,boltz,smul_smul,show -(1/2:ℝ)*β = -(β/2) by ring]

end TwoD.B

