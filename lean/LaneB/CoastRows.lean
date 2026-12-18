import LaneB.Coast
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
def innerStrip (s : Finset (Torus L)) (p w : ℕ) :=
  Finset.univ.filter fun x => distanceTo s x ≤ p ∧ p < distanceTo s x + w

def coastCount (m w z : ℕ) := (coastSide m)^2*w*z

theorem strip_sum (s : Finset (Torus L)) (b w k : ℕ) (hb : b+k ≤ 5*h)
    (hs : s.Nonempty) :
    ∑ i ∈ Finset.range k, (innerStrip s (b+i) w).card ≤ (ballOn s (5*h)).card*w := by
  let f (x : Torus L) (i : ℕ) := distanceTo s x ≤ b+i ∧ b+i < distanceTo s x + w
  have he (i : ℕ) (hi : i ∈ Finset.range k) :
      innerStrip s (b+i) w = (ballOn s (5*h)).filter fun x => f x i := by
    ext x
    have hu := Finset.mem_range.mp hi
    simp only [innerStrip,Finset.mem_filter,Finset.mem_univ,true_and,ball_iff hs,f]
    omega
  have hc (x : Torus L) : ((Finset.range k).filter (f x)).card ≤ w := by
    apply le_trans _ (Finset.card_range w).le
    apply Finset.card_le_card_of_injOn (fun i => b+i-distanceTo s x)
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      unfold f at hh
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro i hi j hj he'
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      unfold f at h₁ h₂
      dsimp only at he'
      omega
  rw [Finset.sum_congr rfl (fun i hi => congrArg Finset.card (he i hi))]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [Finset.card_filter] at hc
  exact (Finset.sum_le_sum (s := ballOn s (5*h)) (fun x _ => hc x)).trans_eq
    (by rw [Finset.sum_const,smul_eq_mul])

theorem coast_level (hi : Island h m s) (hs : s.Nonempty) (hh : h ≤ 11*k) (hk : 0 < k)
    (w b : ℕ) (hb : b+k ≤ 5*h) :
    ∃ p, b ≤ p ∧ p < b+k ∧ (innerStrip s p w).card ≤ (coastSide m)^2*w*k := by
  have hg := (strip_sum s b w k hb hs).trans (Nat.mul_le_mul_right w (coast_area hi hh hk))
  by_contra! hn
  have he : ∑ _i ∈ Finset.range k, (coastSide m)^2*w*k <
      ∑ i ∈ Finset.range k, (innerStrip s (b+i) w).card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne') fun i h' =>
      hn (b+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left (Finset.mem_range.mp h') _)
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at he
  have hh' := he.trans_le hg
  unfold coastArea at hh'
  exact (lt_irrefl _) (hh'.trans_eq (by ring))

theorem coast_indices (hf : Sheet d₀ r J z F) (hs : s.Nonempty) {p w a : ℕ}
    (hr : ⌈r⌉₊ ≤ w) (ha : (innerStrip s p w).card ≤ a) :
    (cutIndices F (ballOn s p)).card ≤ a*z := by
  have hh (i) (hi : i ∈ cutIndices F (ballOn s p)) :
      ∃ x ∈ innerStrip s p w, x ∈ F.supp i := by
    obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ :=
      break_points (s := ballOn s p) (t := F.supp i) (Finset.mem_filter.mp hi).2
    have hd : torusDist x y ≤ w := (Nat.cast_le.mp (((hf.2 i).2 _ hx _ hy).trans
      (Nat.le_ceil _))).trans hr
    rw [ball_iff hs] at hx' hy'
    have := dist_lipschitz s y x
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx',by omega⟩,hx⟩
  have hc := count_by_site hf (b := fun _ => 0) (fun _ => innerStrip s p w) (fun _ => ha) hh 0
  simpa using hc

theorem coast_rim (hf : Sheet d₀ r J z F) (hs : s.Nonempty) (hr : ⌈r⌉₊ ≤ k)
    {p : ℕ} (i) (hi : i ∈ cutIndices F (ballOn s p)) : F.supp i ⊆ rim s p k := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ :=
    break_points (s := ballOn s p) (t := F.supp i) (Finset.mem_filter.mp hi).2
  rw [ball_iff hs] at hx' hy'
  intro u hu
  have hd (a) (ha : a ∈ F.supp i) (b) (hb : b ∈ F.supp i) : torusDist a b ≤ k :=
    (Nat.cast_le.mp (((hf.2 i).2 _ ha _ hb).trans (Nat.le_ceil _))).trans hr
  have h₁ := (dist_lipschitz s u x).trans (Nat.add_le_add_left (hd x hx u hu) _)
  have h₂ := (dist_lipschitz s y u).trans (Nat.add_le_add_left (hd u hu y hy) _)
  rw [in_rim]
  unfold offset
  omega

end TwoD.B

