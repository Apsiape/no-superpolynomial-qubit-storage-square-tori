import LaneD.Tracked
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
theorem track_raw {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {z : ℂ} (hz : |z.re| ≤ s₀ b) {Q : Op (Config d × κ)} {t M : ℝ} (hm : 0 ≤ M)
    (he : AllTracked z (β • energy h) (energy h) Q F t M)
    {n : ℕ} {A : Alg d} (ha : Raw F n A) :
    Tracked z (β • energy h) Q (turn (energy h) t A) (n*unitCost b^n*M) := by
  let _ := config_ne d
  obtain ⟨f,rfl,hf⟩ := ha
  have hc := unitCost_ge b
  have hc0 := one_pos.trans hc
  have hk := energy_hermitian h
  induction n with
  | zero => simpa only [List.ofFn_zero,List.prod_nil,turn_eq hk,move_one,Nat.cast_zero,zero_mul] using track_one z (β • energy h) Q
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,turn_prod hk]
    obtain ⟨x,a,hx⟩ := hf 0
    rw [hx]
    have ha : Raw F n (List.ofFn fun i : Fin n => f i.succ).prod :=
      ⟨_,rfl,fun i => hf i.succ⟩
    apply track_mono (track_mul (scaled_herm hk β) hc0 (pow_pos hc0 n) (letter_wing hh F x a hz t)
      (word_wing hh (turn_word hk t ha) hz) (he x a) (ih _ fun i => hf i.succ))
    rw [pow_succ' (unitCost b),Nat.cast_succ]
    have hz := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.le (pow_nonneg hc0.le n)) hm
    unfold unitCost at *
    linarith only [hz]

theorem track_term {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {z : ℂ} (hz : |z.re| ≤ s₀ b) {Q : Op (Config d × κ)} {t M : ℝ} (hm : 0 ≤ M)
    (he : AllTracked z (β • energy h) (energy h) Q F t M) (i : Fin h.count) :
    Tracked z (β • energy h) Q (turn (energy h) t (β • h.term i)) (termCost b * M) := by
  obtain ⟨n,c,U,hu,hc,hr⟩ := expand_term hh F i
  let k := (h.supp i).card
  have hk : k ≤ b.m₀ := (hh.2 i).1
  have hp := unitCost_ge b
  have h0 := one_pos.trans hp
  have hw := wordCost_nn b
  have hl := track_sum Finset.univ (fun j => c j • turn (energy h) t (U j))
    (fun j => ‖c j‖ * (k * unitCost b^k*M)) (fun j _ => track_scale (track_raw hh hz hm he (hr j)) (c j))
  rw [← Finset.sum_mul] at hl
  rw [hu,turn_eq (energy_hermitian h)]
  have hsum (z : ℂ) : move (energy h) z (∑ j, c j • U j) =
      ∑ j, c j • move (energy h) z (U j) := by
    change moveMap (energy h) z (∑ j, c j • U j) = _
    simp only [map_sum,map_smul]
    rfl
  rw [hsum]
  simp only [turn_eq (energy_hermitian h)] at hl
  refine track_mono hl ?_
  rw [← mul_assoc,← mul_assoc,termCost]
  gcongr
  exact hp.le

theorem track_local {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {z : ℂ} (hz : |z.re| ≤ s₀ b) {Q : Op (Config d × κ)} {t M : ℝ} (hm : 0 ≤ M)
    (he : AllTracked z (β • energy h) (energy h) Q F t M) (x : S) (a : Labels d x) :
    Tracked z (β • energy h) Q (turn (energy h) t (bracket (β • energy h) (letter F x a)))
      (speed b*M) := by
  let _ := config_ne d
  let H := energy h
  let T := touching h {x}
  let A := letter F x a
  let R := 2 * (2*b.J₀ + unitCost b * termCost b)
  have hj := one_pos.trans_le b.hJ
  have hc := one_pos.trans (unitCost_ge b)
  have hr : 0 ≤ R := by have := termCost_nn b;unfold R; positivity
  have hk := energy_hermitian h
  have hi (i : Fin h.count) :
      Tracked z (β • H) Q (turn H t (bracket (β • h.term i) A)) (R*M) := by
    have h1 := track_term hh hz hm he i
    have h2 := he x a
    have tw (v : ℝ) (hv : |v| ≤ s₀ b) := turn_wing hh (hh.2 i).1
      (local_scale (term_local h i) β) (hh.2 i).2 hv t
    have htw := mul_pos (by norm_num : (0:ℝ) < 2) hj
    have h3 := track_mul (scaled_herm hk β) htw hc (tw _ hz) (letter_wing hh F x a hz t) h1 h2
    have h4 := track_mul (scaled_herm hk β) hc htw (letter_wing hh F x a hz t) (tw _ hz) h2 h1
    have h5 : turn H t (bracket (β • h.term i) A) =
        turn H t (β • h.term i)*turn H t A - turn H t A * turn H t (β • h.term i) := by
      simp only [H,turn_eq hk,bracket,move_sub,move_mul]
    rw [h5]
    exact track_mono (track_sub h3 h4) (by unfold R;apply le_of_eq;unfold unitCost;ring)
  rw [bracket_sum h β _ _ (letter_local F x a)]
  have hturn (f : Fin h.count → Alg d) :
      turn H t (∑ i ∈ T, f i) = ∑ i ∈ T, turn H t (f i) :=
    map_sum (calcLin hk (fun w => Complex.exp (Complex.I*t*w))) f T
  rw [hturn]
  refine track_mono (track_sum _ _ (fun _ => R*M) (fun i _ => hi i)) ?_
  have hc' : T.card ≤ b.I₀ := by simpa using touching_card hh {x}
  rw [Finset.sum_const,nsmul_eq_mul,speed,mul_assoc (b.I₀:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (mul_nonneg hr hm)



end TwoD.D
