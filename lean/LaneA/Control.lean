import LaneA.Words
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 315000


def Good (b : Bounds) (K X A : Op ι) (M : ℝ) : Prop :=
  ∀ U V : Op ι, Wing K (-(s₀ b/2)) U 1 → Wing K (s₀ b/2) V 1 →
    ‖liftK K (U * bracket A X * V)‖ ≤ M

theorem product_est {K U V : Op ι} {s p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : Wing K (-s) U p) (hv : Wing K s V q) (Y : Op ι) (M : ℝ)
    (h : ∀ A B, Wing K (-s) A 1 → Wing K s B 1 → ‖liftK K (A*Y*B)‖ ≤ M) :
    ‖liftK K (U * Y * V)‖ ≤ p*q*M := by
  have he := h _ _ (wing_scale hp hu) (wing_scale hq hv)
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,norm_smul,norm_smul,
    norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_pos hq,inv_mul_le_iff₀ hp,inv_mul_le_iff₀ hq,mul_left_comm,← mul_assoc] at he
  exact he

def unitCost (b : Bounds) := 2 * width b
theorem unitCost_ge (b : Bounds) : 1 < unitCost b := by
  unfold unitCost width
  linarith [sq_nonneg (b.d₀:ℝ)]

theorem word_wing {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {n : ℕ} {A : Alg d} (ha : WordAt F (energy h) n A)
    {v : ℝ} (hv : |v| ≤ s₀ b) : Wing (β • energy h) v A (unitCost b ^ n) := by
  let _ := config_ne d
  obtain ⟨f,rfl,hf⟩ := ha
  induction n with
  | zero => simpa using wing_one (β • energy h) v
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,pow_succ' (unitCost b)]
    obtain ⟨x,a,t,he⟩ := hf 0
    rw [he]
    exact wing_mul (letter_wing hh F x a hv t) (ih _ (fun i => hf i.succ))

theorem half_left (b : Bounds) : |-(s₀ b/2)| ≤ s₀ b := by
  rw [abs_neg,abs_of_pos (half_pos (s₀_pos _))]
  linarith [s₀_pos b]
theorem half_right (b : Bounds) : |s₀ b/2| ≤ s₀ b := by simpa using half_left b

theorem scaled_herm {H : Op ι} (hh : H.IsHermitian) (β : ℝ) : (β • H).IsHermitian :=
  hh.smul (by simp [IsSelfAdjoint])

theorem kms_strip (b : Bounds) (β : ℝ) (_ : 0 < β) : ∃ C : ℝ, 1 < C ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] (e : Sites S) (h : Interaction e), Bounded b β h →
    ∀ (F : Tests e) m n U V Y, WordAt F (energy h) m U → WordAt F (energy h) n V →
    let W := G β (energy h)
    kmsNorm W (U*Y*V) ≤ C^(m+n) * ‖Y‖^(1-alpha b) * (kmsNorm W Y)^(alpha b) := by
  refine ⟨unitCost b,unitCost_ge b,?_⟩
  intro S _ _ e h hh F m n U V Y hu hv W
  let _ := config_ne e
  have hk := scaled_herm (energy_hermitian h) β
  have hc : 0 < unitCost b := one_pos.trans (unitCost_ge b)
  have he := product_est (pow_pos hc m) (pow_pos hc n) (word_wing hh hu (half_left b))
    (word_wing hh hv (half_right b)) Y _ (fun _ _ hl hr => wing_est b hk hl hr Y)
  rw [liftK_norm hk,liftK_norm hk,G_scale,← pow_add,← mul_assoc] at he
  exact he

def Each (b : Bounds) (K H X : Alg d) (F : Tests d) (t M : ℝ) : Prop :=
  ∀ x a, Good b K X (turn H t (letter F x a)) M

theorem good_mul {b : Bounds} {K X A B : Op ι} {p q M N : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : Wing K (-(s₀ b/2)) A p) (hb : Wing K (s₀ b/2) B q)
    (h1 : Good b K X A M) (h2 : Good b K X B N) :
    Good b K X (A*B) (p*N+q*M) := by
  intro U V hu hv
  have he : U * bracket (A*B) X * V =
      U*A*bracket B X*V + U*bracket A X*(B*V) := by
    simp only [bracket,mul_sub,sub_mul,mul_assoc];abel
  rw [he,map_add]
  have hl := wing_mul hu ha
  have hr := wing_mul hb hv
  rw [one_mul] at hl
  rw [mul_one] at hr
  have hx := product_est hp one_pos hl hv (bracket B X) N h2
  have hy := product_est one_pos hq hu hr (bracket A X) M h1
  rw [mul_one] at hx
  rw [one_mul] at hy
  exact (norm_add_le _ _).trans (add_le_add hx hy)


theorem good_mono {b : Bounds} {K X A : Op ι} {M N : ℝ}
    (ha : Good b K X A M) (hm : M ≤ N) : Good b K X A N :=
  fun U V hu hv => (ha U V hu hv).trans hm

theorem turn_zero {H : Op ι} (hh : H.IsHermitian) (A : Op ι) :
    turn H 0 A = A := by simp only [turn_eq hh,Complex.ofReal_zero,mul_zero,move_zero]

theorem turn_prod {H : Op ι} (hh : H.IsHermitian) (A B : Op ι) (t : ℝ) :
    turn H t (A*B) = turn H t A * turn H t B := by simp only [turn_eq hh,move_mul]

theorem turn_word {F : Tests d} {n : ℕ} {A H : Alg d} (hh : H.IsHermitian) (t : ℝ)
    (ha : Raw F n A) : WordAt F H n (turn H t A) := by
  obtain ⟨f,rfl,hf⟩ := ha
  refine ⟨fun i => turn H t (f i),?_,fun i => ?_⟩
  · clear hf
    induction n with
    | zero => simp [turn_eq hh,move_one]
    | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,turn_prod hh,ih]
  obtain ⟨x,a,he⟩ := hf i
  exact ⟨x,a,t,congrArg (turn H t) he⟩

theorem good_raw {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {t M : ℝ} (hm : 0 ≤ M)
    (he : Each b (β • energy h) (energy h) X F t M)
    {n : ℕ} {A : Alg d} (ha : Raw F n A) :
    Good b (β • energy h) X (turn (energy h) t A) (n*unitCost b^n*M) := by
  obtain ⟨f,rfl,hf⟩ := ha
  have hc := unitCost_ge b
  have hc0 := one_pos.trans hc
  have hk := energy_hermitian h
  induction n with
  | zero => intro U V _ _;simp [turn_eq hk,move_one,bracket]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,turn_prod hk]
    obtain ⟨x,a,hx⟩ := hf 0
    rw [hx]
    have ha : Raw F n (List.ofFn fun i : Fin n => f i.succ).prod :=
      ⟨_,rfl,fun i => hf i.succ⟩
    apply good_mono (good_mul hc0 (pow_pos hc0 n) (letter_wing hh F x a (half_left b) t)
      (word_wing hh (turn_word hk t ha) (half_right b)) (he x a) (ih _ fun i => hf i.succ))
    rw [pow_succ' (unitCost b),Nat.cast_succ]
    have hz := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.le (pow_nonneg hc0.le n)) hm
    unfold unitCost at *
    linarith only [hz]

theorem good_sum {b : Bounds} {K X : Op ι} {I : Type} (s : Finset I)
    (f : I → Op ι) (M : I → ℝ) (h : ∀ i ∈ s, Good b K X (f i) (M i)) :
    Good b K X (∑ i ∈ s, f i) (∑ i ∈ s, M i) := by
  intro U V hu hv
  simp only [bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi U V hu hv)

theorem good_scale {b : Bounds} {K X A : Op ι} {M : ℝ}
    (h : Good b K X A M) (c : ℂ) : Good b K X (c • A) (‖c‖ * M) := by
  intro U V hu hv
  simp only [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h U V hu hv) (norm_nonneg _)

theorem good_sub {b : Bounds} {K X A B : Op ι} {M N : ℝ}
    (h : Good b K X A M) (g : Good b K X B N) : Good b K X (A-B) (M+N) := by
  intro U V hu hv
  rw [show bracket (A-B) X = bracket A X - bracket B X by
    simp only [bracket,mul_sub,sub_mul]; abel,mul_sub,sub_mul,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h U V hu hv) (g U V hu hv))


def termCost (b : Bounds) : ℝ := wordCost b * b.m₀ * unitCost b ^ b.m₀

theorem termCost_nn (b : Bounds) : 0 ≤ termCost b := by
  have := wordCost_nn b
  have := one_pos.trans (unitCost_ge b)
  unfold termCost
  positivity

theorem good_term {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {t M : ℝ} (hm : 0 ≤ M)
    (he : Each b (β • energy h) (energy h) X F t M) (i : Fin h.count) :
    Good b (β • energy h) X (turn (energy h) t (β • h.term i)) (termCost b * M) := by
  obtain ⟨n,c,U,hu,hc,hr⟩ := expand_term hh F i
  let k := (h.supp i).card
  have hk : k ≤ b.m₀ := (hh.2 i).1
  have hp := unitCost_ge b
  have h0 := one_pos.trans hp
  have hw := wordCost_nn b
  have hl := good_sum Finset.univ (fun j => c j • turn (energy h) t (U j))
    (fun j => ‖c j‖ * (k * unitCost b^k*M)) (fun j _ => good_scale (good_raw hh hm he (hr j)) (c j))
  rw [← Finset.sum_mul] at hl
  rw [hu,turn_eq (energy_hermitian h)]
  have hsum (z : ℂ) : move (energy h) z (∑ j, c j • U j) =
      ∑ j, c j • move (energy h) z (U j) := by
    change moveMap (energy h) z (∑ j, c j • U j) = _
    simp only [map_sum,map_smul]
    rfl
  rw [hsum]
  simp only [turn_eq (energy_hermitian h)] at hl
  refine good_mono hl ?_
  rw [← mul_assoc,← mul_assoc,termCost]
  gcongr
  exact hp.le

def speed (b : Bounds) : ℝ := b.I₀ * (2 * (2*b.J₀ + unitCost b * termCost b))

theorem speed_nn (b : Bounds) : 0 ≤ speed b := by
  have := termCost_nn b
  have := one_pos.trans (unitCost_ge b)
  have hj := one_pos.trans_le b.hJ
  unfold speed
  positivity

theorem good_local {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {t M : ℝ} (hm : 0 ≤ M)
    (he : Each b (β • energy h) (energy h) X F t M) (x : S) (a : Labels d x) :
    Good b (β • energy h) X (turn (energy h) t (bracket (β • energy h) (letter F x a)))
      (speed b*M) := by
  let H := energy h
  let T := touching h {x}
  let A := letter F x a
  let R := 2 * (2*b.J₀ + unitCost b * termCost b)
  have hj := one_pos.trans_le b.hJ
  have hc := one_pos.trans (unitCost_ge b)
  have hr : 0 ≤ R := by have := termCost_nn b;unfold R; positivity
  have hk := energy_hermitian h
  have hi (i : Fin h.count) :
      Good b (β • H) X (turn H t (bracket (β • h.term i) A)) (R*M) := by
    have h1 := good_term hh hm he i
    have h2 := he x a
    have tw (v : ℝ) (hv : |v| ≤ s₀ b) := turn_wing hh (hh.2 i).1
      (local_scale (term_local h i) β) (hh.2 i).2 hv t
    have htw := mul_pos (by norm_num : (0:ℝ) < 2) hj
    have h3 := good_mul htw hc (tw _ (half_left b)) (letter_wing hh F x a (half_right b) t) h1 h2
    have h4 := good_mul hc htw (letter_wing hh F x a (half_left b) t) (tw _ (half_right b)) h2 h1
    have h5 : turn H t (bracket (β • h.term i) A) =
        turn H t (β • h.term i)*turn H t A - turn H t A * turn H t (β • h.term i) := by
      simp only [H,turn_eq hk,bracket,move_sub,move_mul]
    rw [h5]
    exact good_mono (good_sub h3 h4) (by unfold R;apply le_of_eq;unfold unitCost;ring)
  rw [bracket_sum h β _ _ (letter_local F x a)]
  have hturn (f : Fin h.count → Alg d) :
      turn H t (∑ i ∈ T, f i) = ∑ i ∈ T, turn H t (f i) :=
    map_sum (calcLin hk (fun w => Complex.exp (Complex.I*t*w))) f T
  rw [hturn]
  refine good_mono (good_sum _ _ (fun _ => R*M) (fun i _ => hi i)) ?_
  have hc' : T.card ≤ b.I₀ := by simpa using touching_card hh {x}
  rw [Finset.sum_const,nsmul_eq_mul,speed,mul_assoc (b.I₀:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (mul_nonneg hr hm)


theorem good_energy {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {F : Tests d} {X : Alg d} {M : ℝ} (hm : 0 ≤ M)
    (he : Each b (β • energy h) (energy h) X F 0 M) (hb : 0 < β) :
    ‖liftK (β • energy h) (bracket (energy h) X)‖ ≤
      ((b.I₀:ℝ) * termCost b / β) * Fintype.card S * M := by
  let _ := config_ne d
  let K := β • energy h
  let T := touching h Finset.univ
  have ht : T.card ≤ Fintype.card S * b.I₀ := by
    simpa using touching_card hh Finset.univ
  have h1 (i : Fin h.count) : ‖liftK K (bracket (β • h.term i) X)‖ ≤ termCost b * M := by
    have h0 := good_term hh hm he i 1 1 (wing_one _ _) (wing_one _ _)
    simpa only [one_mul,mul_one,turn_zero (energy_hermitian h)] using h0
  apply le_of_mul_le_mul_left _ hb
  have h0 : bracket (β • energy h) X = β • bracket (energy h) X := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]
  have eq : ‖liftK (β • energy h) (bracket (β • energy h) X)‖ =
      β * ‖liftK (β • energy h) (bracket (energy h) X)‖ := by
    rw [h0,← Complex.coe_smul β (bracket (energy h) X),map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  rw [← eq]
  rw [bracket_sum h β _ _ (localizes_univ X),map_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := T) (g := fun _ => termCost b * M) (fun i _ => h1 i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hn := termCost_nn b
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) (mul_nonneg hn hm)).trans
  rw [Nat.cast_mul]
  apply le_of_eq;field_simp

end TwoD.A
