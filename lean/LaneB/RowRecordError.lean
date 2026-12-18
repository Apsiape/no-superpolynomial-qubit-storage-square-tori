import LaneB.RowError

/- Adapted from the accepted lane A, J4, LaneJ/RecordError.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

set_option maxHeartbeats 900000

structure Sample (s v : Finset S) (k e : ℝ) (T X Y : Alg d) : Prop where
  support : Supported d s X
  pos : 0 ≤ X
  estimate : Estimate s k e T (keep d v X) Y

variable {T U : Alg d} {k l e f : ℝ}

theorem sample_mul (hd : Disjoint s t) (h : Sample s v k e T A B)
    (g : Sample t v l f U X Y) (he : 0 ≤ e) (hf : 0 ≤ f) (hk : 0 ≤ k) :
    Sample (s ∪ t) v (k*l) (e*l+f*k) (T*U) (A*X) (B*Y) := by
  refine ⟨(supported_prod _ _ _ _ h.support g.support).1,sep_mul hd h.support g.support h.pos g.pos,?_⟩
  rw [keep_product _ hd h.support g.support]
  exact estimate_mul hd h.estimate g.estimate he hf hk

theorem sample_mid (h : Sample s v k e T A B) (g : Sample s v k e T X Y) :
    Sample s v k e T ((1/2:ℝ) • (A+X)) ((1/2:ℝ) • (B+Y)) := by
  refine ⟨sup_smul _ (sup_add h.support g.support),mid_pos h.pos g.pos,?_⟩
  rw [map_smul,map_add]
  exact estimate_mid h.estimate g.estimate

structure Row (s v : Finset S) (e M : ℝ) (p : Tile (Alg d)) (r : Face (Alg d)) : Prop where
  ext : Sample s v 2 e r.d p.ext r.d
  left : ∀ a, 0 ≤ a → a ≤ M → Sample s v 2 e r.u (p.left a) ((projected r).left a)
  right : ∀ b, 0 ≤ b → b ≤ M → Sample s v 2 e r.d (p.right b) r.d
  hi : Sample s v 2 e r.u p.protect r.u
  lo : Sample s v 2 e r.u p.reverse (r.u+r.e)

def cost (e : ℝ) (m : ℕ) := (m:ℝ)*2^(m-1)*e

theorem cost_step (e : ℝ) (n : ℕ) : e*2^n + cost e n*2 = cost e (n+1) := by
  cases n with
  | zero => simp [cost]
  | succ n =>
    simp only [cost,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem sample_step {m : ℕ} (hd : Disjoint s t) (h : Sample s v 2 e T A B)
    (g : Sample t v (2^m) (cost e m) U X Y) (he : 0 ≤ e) :
    Sample (s ∪ t) v (2^(m+1)) (cost e (m+1)) (T*U) (A*X) (B*Y) := by
  rw [pow_succ',← cost_step]
  exact sample_mul hd h g he (by unfold cost; positivity) (by norm_num)

variable {I : Type}

def footprint (w : I → Finset S) (is : List I) := (is.map w).foldr (· ∪ ·) ∅

theorem footprint_cons (w : I → Finset S) (i : I) (is : List I) :
    footprint w (i::is) = w i ∪ footprint w is := rfl

theorem mem_footprint (w : I → Finset S) (is : List I) (x : S) :
    x ∈ footprint w is ↔ ∃ i ∈ is, x ∈ w i := by
  induction is with
  | nil => simp [footprint]
  | cons i is ih => simp only [footprint_cons,Finset.mem_union,ih,List.mem_cons]; grind

theorem footprint_sep {w : I → Finset S} {is : List I} {i : I}
    (hs : ∀ j ∈ is, Disjoint (w i) (w j)) : Disjoint (w i) (footprint w is) := by
  rw [Finset.disjoint_left]
  intro x hx he
  obtain ⟨j,hj,hx'⟩ := (mem_footprint w is x).mp he
  exact Finset.disjoint_left.mp (hs j hj) hx hx'

theorem joint_error {is : List I} {w : I → Finset S} {M : ℝ}
    {p : I → Tile (Alg d)} {r : I → Face (Alg d)}
    (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, Row (w i) v e M (p i) (r i))
    (he : 0 ≤ e) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hma : 2^is.length*a ≤ M) (hmb : 2^is.length*b ≤ M) (i j : ℕ) :
    Sample (footprint w is) v (2^is.length) (cost e is.length)
      (marginal (is.map r) 0 i) (joint (is.map p) a b i j)
      (joint ((is.map r).map projected) a b i j) := by
  induction is generalizing i j a b with
  | nil =>
    simp only [List.map_nil,List.length_nil,pow_zero,cost,Nat.cast_zero,zero_mul,joint,marginal]
    have ht : Supported d (footprint w []) (1:Alg d) := sup_one _ _
    refine ⟨ht,zero_le_one,?_⟩
    rw [keep_fixed (sup_one d v)]
    exact ⟨ht,ht,ht,zero_le_one,zero_le_one,zero_le_one,by simp,by simp,by simp,by simp⟩
  | cons x is ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hs
    have ht := h x (by simp)
    have hg := footprint_sep hd
    have go := ih hs (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,pow_succ,mul_assoc] at hma hmb
    have hm : 0 ≤ M := le_trans (by positivity) hma
    have ma : 2^is.length*a ≤ M := (by nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^is.length) ha] : 2^is.length*a ≤ 2^is.length*(2*a)).trans hma
    have mb : 2^is.length*b ≤ M := (by nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^is.length) hb] : 2^is.length*b ≤ 2^is.length*(2*b)).trans hmb
    have ha' := (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := is.length))).trans ma
    have hb' := (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := is.length))).trans mb
    cases i <;> cases j <;>
      simp only [List.map_cons,List.length_cons,List.length_map,footprint_cons,joint,marginal,zero_smul,add_zero]
    · exact sample_step hg ht.ext (go a b ha hb ma mb _ _) he
    · exact sample_step hg (ht.right b hb hb') (go a b ha hb ma mb _ _) he
    · exact sample_step hg (ht.left a ha ha') (go a b ha hb ma mb _ _) he
    · exact sample_mid
        (sample_step hg ht.hi (go (2*a) 0 (by positivity) le_rfl hma (by simpa using hm) _ _) he)
        (sample_step hg ht.lo (go 0 (2*b) le_rfl (by positivity) (by simpa using hm) hmb _ _) he)

def bias (m : ℕ) := ((m:ℝ)+1)/2
def allowance (m : ℕ) := 2^m*bias m

theorem record_error {is : List I} {w : I → Finset S}
    {p : I → Tile (Alg d)} {r : I → Face (Alg d)}
    (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, Row (w i) v e (allowance is.length) (p i) (r i))
    (he : 0 ≤ e) (i : ℕ) :
    let m := is.length
    Close (cost e m) (avg m (fun j => keep d v (joint (is.map p) (bias m) (bias m) i j)))
      (marginal (is.map r) 0 i) := by
  have hb : 0 ≤ bias is.length := by unfold bias; positivity
  have ht := estimate_avg (n := is.length) fun j =>
    (joint_error hs h he _ _ hb hb le_rfl le_rfl i j).estimate
  have hc := cancel_row (is.map r) (bias is.length) i
  rw [List.length_map] at hc
  change avg is.length (joint _ (bias _) _ _) = _ at hc
  rw [hc, sub_add_cancel] at ht
  exact ht

end TwoD.B
