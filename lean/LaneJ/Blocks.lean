import LaneJ.Distance

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {n : ℕ}

def block (p : Torus n) := (p.1.val / 100, p.2.val / 100)
def sparse (l : Finset (Torus n)) := Set.InjOn block (↑l : Set (Torus n))

/- Use a single lift relative to the initial point. Even the diameter 16
   window around that point sees at most two block numbers per axis. -/
def liftPos (a x : Fin n) :=
  if x.val+8 < a.val then x.val+2*n else if a.val+8 < x.val then x.val else x.val+n

theorem lift_near {a x : Fin n} (h : cycleDist a x ≤ 8) :
    a.val+n ≤ liftPos a x + 8 ∧ liftPos a x ≤ a.val+n+8 := by
  simp only [cycleDist] at h
  unfold liftPos
  split_ifs <;> omega

theorem lift_block {a x y : Fin n} (hn : 100 ∣ n)
    (h : liftPos a x / 100 = liftPos a y / 100) : x.val / 100 = y.val / 100 := by
  obtain ⟨k,hk⟩ := hn
  unfold liftPos at h
  split_ifs at h <;> omega

def bin (a x : Fin n) : Fin 2 :=
  ⟨min 1 (liftPos a x / 100 - (a.val+n-8)/100), by omega⟩

theorem bin_inj {a x y : Fin n} (hn : 100 ∣ n)
    (hx : cycleDist a x ≤ 8) (hy : cycleDist a y ≤ 8) (he : bin a x = bin a y) :
    x.val/100 = y.val/100 := by
  have h₁ := lift_near hx
  have h₂ := lift_near hy
  have h := congrArg Fin.val he
  simp only [bin] at h
  apply lift_block (a := a) hn
  omega

def window (l : Finset (Torus n)) (p : Torus n) (r : ℕ) :=
  l.filter (fun q => torusDist p q ≤ r)

theorem window_four {l : Finset (Torus n)} (hn : 100 ∣ n) (hl : sparse l)
    (p : Torus n) : (window l p 8).card ≤ 4 := by
  let f : window l p 8 → Fin 2 × Fin 2 := fun x => (bin p.1 x.val.1,bin p.2 x.val.2)
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp x.property
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp y.property
    apply Subtype.ext
    apply hl hx hy
    exact Prod.ext (bin_inj hn (max_le_iff.mp hx').1 (max_le_iff.mp hy').1 (congrArg Prod.fst h))
      (bin_inj hn (max_le_iff.mp hx').2 (max_le_iff.mp hy').2 (congrArg Prod.snd h))
  simpa using Fintype.card_le_of_injective f hi

def nextTo (l : Finset (Torus n)) (p q : Torus n) := q ∈ l ∧ torusDist p q ≤ 2
abbrev walk (l : Finset (Torus n)) := Relation.ReflTransGen (nextTo l)

theorem crossing {l : Finset (Torus n)} {a p q : Torus n} {r : ℕ}
    (h : walk l p q) (hp : torusDist a p ≤ r) (hq : r < torusDist a q) :
    ∃ x ∈ l, r < torusDist a x ∧ torusDist a x ≤ r+2 := by
  induction h with
  | refl => omega
  | @tail x y _ he ih =>
    rcases le_or_gt (torusDist a x) r with hx|hx
    · exact ⟨y,he.1,hq,(torus_triangle a x y).trans (Nat.add_le_add hx he.2)⟩
    · exact ih hx

theorem walk_growth {l : Finset (Torus n)} {p q : Torus n} (hp : p ∈ l)
    (h : walk l p q) (r : ℕ) (hr : 2*r < torusDist p q) :
    r+2 ≤ (window l p (2*(r+1))).card := by
  have hs (s : ℕ) (hh : s < torusDist p q) : (window l p s).card < (window l p (s+2)).card := by
    obtain ⟨x,hx,ht,hx'⟩ := crossing h (by rw [torus_refl]; omega) hh
    apply Finset.card_lt_card
    constructor
    · intro y hy
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨a,b.trans (Nat.le_add_right _ _)⟩
    · intro g
      have he := g (show x ∈ window l p (s+2) from Finset.mem_filter.mpr ⟨hx,hx'⟩)
      exact ht.not_ge (Finset.mem_filter.mp he).2
  induction r with
  | zero =>
    have h0 : 0 < (window l p 0).card :=
      Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(torus_refl _).le⟩⟩
    exact Nat.succ_le_of_lt ((show 1 ≤ (window l p 0).card from h0).trans_lt (hs 0 hr))
  | succ r ih =>
    rw [Nat.mul_succ]
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hs _ hr))

theorem sparse_walk {l : Finset (Torus n)} (hn : 100 ∣ n) (hl : sparse l)
    {p q : Torus n} (hp : p ∈ l) (h : walk l p q) : torusDist p q ≤ 6 := by
  by_contra! hh
  exact (by decide : ¬ 5 ≤ 4) ((walk_growth hp h 3 hh).trans (window_four hn hl p))

theorem walk_bound {l : Finset (Torus n)} (hn : 100 ∣ n) (hl : sparse l)
    {p q : Torus n} (h : walk l p q) : torusDist p q ≤ 8 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [torus_refl]; omega
  | @head a b e hab _ =>
    exact (torus_triangle _ b _).trans (Nat.add_le_add e.2 (sparse_walk hn hl e.1 hab))

theorem last_forced {l f : Finset (Torus n)} {p q : Torus n} (h : walk (l ∪ f) p q) :
    ∃ x, (x = p ∨ x ∈ f) ∧ walk l x q := by
  induction h with
  | refl => exact ⟨p,Or.inl rfl,.refl⟩
  | @tail a b _ e ih =>
    rcases Finset.mem_union.mp e.1 with he|he
    · obtain ⟨x,hx,h⟩ := ih
      exact ⟨x,hx,h.tail ⟨he,e.2⟩⟩
    · exact ⟨b,Or.inr he,.refl⟩

theorem walk_rev {l : Finset (Torus n)} {p q : Torus n} (hp : p ∈ l)
    (h : walk l p q) : walk l q p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b e _ ih => exact (ih e.1).tail ⟨hp,by rw [torus_symm]; exact e.2⟩

def inBlock (f : Finset (Torus n)) := ∀ x ∈ f, ∀ y ∈ f, block x = block y

theorem same_block {x y : Torus n} (he : block x = block y) : torusDist x y ≤ 99 := by
  simp only [block,Prod.mk.injEq] at he
  simp only [torusDist,cycleDist]
  omega

theorem forced_walk {l f : Finset (Torus n)} (hn : 100 ∣ n)
    (hl : sparse l) (hf : inBlock f) {p q : Torus n}
    (hp : p ∈ l ∪ f) (h : walk (l ∪ f) p q) : torusDist p q ≤ 115 := by
  obtain ⟨x,hx,h1⟩ := last_forced h
  rcases hx with rfl|hx
  · exact (walk_bound hn hl h1).trans (by decide)
  obtain ⟨y,hy,h2⟩ := last_forced (walk_rev hp h)
  rcases hy with rfl|hy
  · rw [torus_symm]; exact (walk_bound hn hl h2).trans (by decide)
  have h3 := same_block (hf _ hy _ hx)
  have h4 := walk_bound hn hl h2
  rw [torus_symm] at h4
  exact (torus_triangle p y q).trans (Nat.add_le_add h4
    ((torus_triangle y x q).trans (Nat.add_le_add h3 (walk_bound hn hl h1))))

def component (l : Finset (Torus n)) (a : Torus n) :=
  l.filter (fun x => walk l a x)

theorem component_four {l : Finset (Torus n)} (hn : 100 ∣ n)
    (hl : sparse l) {a : Torus n} (ha : a ∈ l) : (component l a).card ≤ 4 := by
  refine (Finset.card_le_card ?_).trans (window_four hn hl a)
  intro x hx
  obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,(sparse_walk hn hl ha h).trans (by decide)⟩

theorem component_size {l f : Finset (Torus n)} (hn : 100 ∣ n)
    (hl : sparse l) (hf : inBlock f) {a : Torus n} (ha : a ∈ l ∪ f) :
    (component (l ∪ f) a).card ≤ 231^2 := by
  apply box_card (D := 2) (r := 115) (fun x : Torus n => ![x.1,x.2]) _
  · intro x hx y hy i
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    have he := forced_walk hn hl hf hx ((walk_rev ha h).trans (Finset.mem_filter.mp hy).2)
    fin_cases i
    · exact (max_le_iff.mp he).1
    · exact (max_le_iff.mp he).2
  · intro x y h
    exact Prod.ext (congrFun h 0) (congrFun h 1)

end TwoD.J
