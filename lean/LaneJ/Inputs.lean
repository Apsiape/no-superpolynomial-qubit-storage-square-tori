import Foundation

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

/- §6. Half-open integer cells. Each axis starts at the boundary before
   residue 0. The span inequalities are sums of successive cell widths. -/
structure Lines (L n h : ℕ) where
  pt : Fin n → Fin L
  stop : Fin n → ℕ
  ends : ∀ i, stop i ≤ L
  first : ∀ i, i.val = 0 → (pt i).val = 0
  last : ∀ i, i.val+1 = n → stop i = L
  follows : ∀ i j, i.val+1 = j.val → stop i = (pt j).val
  len : ∀ i, (pt i).val+600*h ≤ stop i ∧ stop i ≤ (pt i).val+900*h
  span : ∀ i j, i.val < j.val →
    stop i + 600*h*(j.val-i.val-1) ≤ (pt j).val
  margin : ∀ i, 600*h*i.val ≤ (pt i).val ∧ stop i + 600*h*(n-1-i.val) ≤ L
  dist : ∀ i j, 600*h*cycleDist i j ≤ cycleDist (pt i) (pt j) ∧
    cycleDist (pt i) (pt j) ≤ 900*h*cycleDist i j
  covers : ∀ x : Fin L, ∃ i, (pt i).val ≤ x.val ∧ x.val < stop i

structure Mesh (L n h : ℕ) where
  hor : Lines L n h
  ver : Lines L n h
  count : 0 < n
  even : 200 ∣ n

def Grid : Prop := ∃ n0 h0 : ℕ, ∀ h : ℕ, h0 ≤ h → ∀ L : ℕ, n0*h ≤ L → ∃ n, Nonempty (Mesh L n h)

variable {L n h : ℕ}

def here (u : Lines L n h) (i : Fin n) (x : Fin L) :=
  (u.pt i).val ≤ x.val ∧ x.val < u.stop i
def inside (u : Lines L n h) (i : Fin n) (x : Fin L) :=
  (u.pt i).val+40*h ≤ x.val ∧ x.val+40*h < u.stop i
def corner (g : Mesh L n h) (i : Torus n) := (g.hor.pt i.1,g.ver.pt i.2)
def colour (i : Torus n) : Bool := decide ((i.1.val+i.2.val)%2 = 0)
def trimmed (g : Mesh L n h) (i : Torus n) : Finset (Torus L) :=
  Finset.univ.filter fun x => here g.hor i.1 x.1 ∧ here g.ver i.2 x.2 ∧
    (inside g.hor i.1 x.1 ∨ inside g.ver i.2 x.2)

def axisPatch (a : Fin L) (r : ℕ) (x : Fin L) := forward a x < r ∨ forward x a ≤ r
def patchAt (g : Mesh L n h) (i : Torus n) (r : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun x =>
    axisPatch (g.hor.pt i.1) r x.1 ∧ axisPatch (g.ver.pt i.2) r x.2
def centre (g : Mesh L n h) (i : Torus n) := patchAt g i (40*h)
def vertex (g : Mesh L n h) (i : Torus n) := patchAt g i (80*h)
def tape (g : Mesh L n h) (b : Bool) :=
  (Finset.univ.filter (fun i => colour i = b)).biUnion (trimmed g)

def rect (L a b c d : ℕ) : Finset (Torus L) :=
  Finset.univ.filter fun p => a ≤ p.1.val ∧ p.1.val < b ∧ c ≤ p.2.val ∧ p.2.val < d
def Rectangle (s : Finset (Torus L)) := ∃ a b c d, s = rect L a b c d
def Island (h m : ℕ) (s : Finset (Torus L)) :=
  (∃ x, ∀ y ∈ s, torusDist x y ≤ m*h) ∧
  ∃ t : Finset (Finset (Torus L)), t.card ≤ m ∧ (∀ r ∈ t, Rectangle r) ∧ t.biUnion id = s
def Pattern (h m : ℕ) (s : Finset (Torus L)) :=
  ∃ t : Finset (Finset (Torus L)), (∀ r ∈ t, Island h m r) ∧
    (∀ r ∈ t, ∀ q ∈ t, r ≠ q → ∀ x ∈ r, ∀ y ∈ q, 30*h ≤ torusDist x y) ∧
    t.biUnion id = s


/- §12, §13. One possible position loss per block. The extra option
   denotes whole-block loss. Positions are ordered by a fixed bijection. -/
abbrev GroupIdx (n : ℕ) := Torus (n/100)
abbrev RecIdx := Option (Fin (10000+1))

def memberAt (_hn : 100 ∣ n) (b : GroupIdx n) (i : Torus 100) : Torus n :=
  (⟨100*b.1.val+i.1.val,by have := b.1.isLt; omega⟩,
   ⟨100*b.2.val+i.2.val,by have := b.2.isLt; omega⟩)

def position : Fin 10000 ≃ Torus 100 :=
  (Fintype.equivFinOfCardEq (by simp [Torus])).symm

def members (hn : 100 ∣ n) (b : GroupIdx n) : List (Torus n) :=
  List.ofFn fun i => memberAt hn b (position i)

def singleLoss (hn : 100 ∣ n) (b : GroupIdx n) (j : Fin (10000+1)) : Finset (Torus n) :=
  if hj : j.val < 10000 then {memberAt hn b (position ⟨j.val,hj⟩)} else ∅

def lostGroup (hn : 100 ∣ n) (b : GroupIdx n) : RecIdx → Finset (Torus n)
  | some j => singleLoss hn b j
  | none => (members hn b).toFinset

def patternAt (hn : 100 ∣ n) (active : Finset (GroupIdx n)) (r : GroupIdx n → RecIdx) :=
  active.biUnion fun i => lostGroup hn i (r i)

def fullLoss (hn : 100 ∣ n) (b : GroupIdx n) (l : Finset (Torus n)) :=
  l ∪ (members hn b).toFinset


/- §§6,12,13. A fixed two-sheet padding. Relabel every retained part of
   a processed interior on side true, including its arms. The exterior
   remains on sheet false. Missing factors may be tracially padded. -/
abbrev Slots (L : ℕ) := Bool × Torus L
def doubled (d : Sites (Torus L)) : Sites (Slots L) :=
  ⟨fun x => d.dim x.2,fun x => d.pos x.2⟩

def original (s : Finset (Torus L)) : Finset (Slots L) :=
  Finset.univ.filter fun x => x.1 = false ∧ x.2 ∈ s
def layers (s : Finset (Torus L)) : Finset (Slots L) :=
  Finset.univ.filter fun x => x.2 ∈ s
def holes (g : Mesh L n h) (l : Finset (Torus n)) := l.biUnion (vertex g)
def interiors (g : Mesh L n h) := holes g Finset.univ
def covered (hn : 100 ∣ n) (p : Finset (GroupIdx n)) :=
  p.biUnion fun a => (members hn a).toFinset
def moved (g : Mesh L n h) (hn : 100 ∣ n) (p : Finset (GroupIdx n)) := holes g (covered hn p)
def region (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n) :=
  holes g (members hn a).toFinset
def route (b : Bool) (s : Finset (Torus L)) (x : Torus L) : Slots L :=
  (if x ∈ s then b else false,x)
def avail (g : Mesh L n h) (hn : 100 ∣ n) (b : Bool) (p : Finset (GroupIdx n))
    (l : Finset (Torus n)) : Finset (Slots L) :=
  (tape g b ∪ holes g l)ᶜ.image (route b (moved g hn p))

abbrev RecordVec (n : ℕ) := GroupIdx n → RecIdx
abbrev JointIdx (n : ℕ) := RecordVec n × RecordVec n
def readSide (b : Bool) (j : JointIdx n) : RecordVec n := if b then j.2 else j.1
def plain (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (b : Bool) (j : JointIdx n) :=
  patternAt hn p (readSide b j)

def unitLaw (δ : ℝ) (j : RecIdx) : ℝ :=
  if j = none then δ else (1-δ) * ((10000:ℝ)+1)⁻¹
def law (δ : ℝ) (r : RecordVec n) := ∏ i, unitLaw δ (r i)


/- §12 final paragraph, §13.2 before (37). Side records index direct
   summands. Labels of unprocessed blocks are independent dummy labels
   with the same law. This keeps the index type fixed. -/
def survives (g : Mesh L n h) (b : Bool) (l : Finset (Torus n)) :=
  (tape g b ∪ holes g l)ᶜ

def pairIdx (b : Bool) (r t : RecordVec n) : JointIdx n :=
  if b then (t,r) else (r,t)

def quad (ρ Z : Op ι) : ℝ := (trace (ρ * (Zᴴ * Z))).re

def insensitive (a : GroupIdx n) {E : Type} (f : JointIdx n → E) : Prop :=
  ∀ j j', (∀ b i, i ≠ a → readSide b j i = readSide b j' i) → f j = f j'

structure Display (d : Sites (Torus L)) (g : Mesh L n h) (hn : 100 ∣ n) where
  state : Finset (GroupIdx n) → JointIdx n → Alg (doubled d)
  put : Bool → Finset (GroupIdx n) → Alg d →⋆ₐ[ℂ] Alg (doubled d)
  start : put false ∅ = put true ∅
  slots : ∀ b p l T, Supported d (survives g b l) T →
    Supported (doubled d) (avail g hn b p l) (put b p T)
  external : ∀ b p a T, Supported d (region g hn a)ᶜ T →
    put b (insert a p) T = put b p T

variable {d : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n}

def selected (V : Display d g hn) (p : Finset (GroupIdx n)) (b : Bool)
    (r : RecordVec n) (Z : Alg d) : ℝ :=
  ∑ t, quad (V.state p (pairIdx b r t)) (V.put b p Z)

structure Initial (V : Display d g hn) (δ : ℝ) (ω : Alg d) : Prop where
  pos : ∀ j, (V.state ∅ j).PosSemidef
  test : ∀ b r Z, selected V ∅ b r Z = law δ r * quad ω Z

structure ReplaceStep (V : Display d g hn) (p : Finset (GroupIdx n)) (a : GroupIdx n) : Prop where
  pos : ∀ j, (V.state (insert a p) j).PosSemidef
  outside : ∀ T : JointIdx n → Alg (doubled d), insensitive a T →
    (∀ j, Supported (doubled d) (layers (region g hn a))ᶜ (T j)) →
    ∑ j, quad (V.state p j) (T j) = ∑ j, quad (V.state (insert a p) j) (T j)
  marginal : ∀ b r Z, Supported d (survives g b (patternAt hn (insert a p) r)) Z →
    selected V (insert a p) b r Z = selected V p b r Z

def Displays (g : Mesh L n h) (hn : 100 ∣ n) (δ : ℝ) (ω : Alg d) :=
  ∃ V : Display d g hn, Initial V δ ω ∧ ∀ p a, a ∉ p → ReplaceStep V p a


/- PROOF §11, steps 1,3,4. The rates for the perimeter estimate are
   chosen after the perimeter growth cost, independently of D and p. -/
structure PerRates where
  A : ℝ
  H : ℝ
  c : ℝ
  v : ℝ
  apos : 0 < A
  faster : A + 4 < H
  cpos : 0 < c
  vpos : 0 < v

def seriesRatio (t : PerRates) (N : ℝ) (h : ℕ) :=
  N * Real.exp (-(t.H-t.A)*(h:ℝ))
def perCost (t : PerRates) (N : ℝ) (h : ℕ) :=
  t.A*N*Real.exp (-t.H*(h:ℝ)) * (∑' s : ℕ, (seriesRatio t N h)^s) +
  t.A*N*Real.exp (t.A*N - t.c*Real.exp (t.v*(h:ℝ)))

def volume (L : ℕ) : ℝ := ((L^2:ℕ):ℝ)
def theta (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) :=
  alpha (boxBounds 2 d₀ r J z β)/2

/- §6 (8),(9) and §9 (21). These fields name a single realization of
   the two cuts. Each patch weight is embedded with identity padding.
   The normalization is included in the exterior congruence factor. -/
structure Frame (d : Sites (Torus L)) (n : ℕ) where
  basis : Matrix.unitaryGroup (Config d) ℂ
  per : Alg d
  trunc : Alg d
  ringSet : Torus n → Finset (Torus L)
  patch : Torus n → Alg d
  K : Alg d
  ω : Alg d

def patchSites (g : Mesh L n h) (f : Frame d n) (i : Torus n) :=
  vertex g i ∪ f.ringSet i

def perErr (f : Frame d n) := ‖f.trunc⁻¹ * f.per - 1‖

/- (8) in the small integrated rate range. The prefactor in perCost
   includes the constant in (6) on [0,1]. -/
def Perimeter (t : PerRates) (h : ℕ) (f : Frame d n) :=
  IsUnit f.trunc ∧ (seriesRatio t (volume L) h ≤ 1/2 →
    perCost t (volume L) h ≤ 1 → perErr f ≤ perCost t (volume L) h)

def TraceTests (ρ σ : Op ι) (ε : ℝ) :=
  ∀ A : Op ι, ‖A‖ ≤ 2 → |quad ρ A - quad σ A| ≤ 4*ε

structure Exterior (g : Mesh L n h) (W : Alg d) (f : Frame d n) (C : ℝ) : Prop where
  separate : ∀ i j, i ≠ j → Disjoint (patchSites g f i) (patchSites g f j)
  margin : ∀ i, f.ringSet i ⊆ (interiors g)ᶜ
  locality : ∀ i, Supported d (patchSites g f i) (f.patch i)
  positive : ∀ i, (f.patch i).PosSemidef
  external : Supported d (interiors g)ᶜ f.K
  weight : f.ω = f.K * (Finset.univ.toList.map f.patch).prod * f.Kᴴ
  state : f.ω.PosSemidef
  unit : mass f.ω = 1
  estimate : ∀ ε : ℝ, perErr f ≤ ε → ε ≤ 1/2 →
    TraceTests f.ω (rotate f.basis W * (rotate f.basis W)ᴴ) (C*ε)

def islandErr (C c N : ℝ) (h : ℕ) (G₀ : ℝ) :=
  C*N^2*Real.exp (C*(h:ℝ))*G₀ + C*N^2*Real.exp (-c*(h:ℝ))

def Islands (h m : ℕ) (W : Alg d) (f : Frame d n) (θ C c : ℝ) :=
  ∀ (F : Tests d) (X : Alg d), HC X → ∀ s, Pattern h m s →
    ∃ A, HC A ∧ Supported d sᶜ A ∧
    rightNorm (rotate f.basis W) (A - rotate f.basis X) ≤
      islandErr C c (volume L) h ((grad F W X)^θ)


/- Lane B, junction. §§11–12. Test a marginal on all retained sites,
   including the whole exterior of the changed region. The test acts by
   identity on unused slots. Tensor padding of a weight has trace one
   in the extra factors. -/
def drawn (d : Sites (Torus L)) (b : Bool) (s : Finset (Torus L))
    (T : Alg d) : Alg (doubled d) :=
  Matrix.of fun i j => if ∀ x, i (!(route b s x).1,x) = j (!(route b s x).1,x) then
    T (fun x => i (route b s x)) (fun x => j (route b s x)) else 0

def retained (g : Mesh L n h) (b : Bool) (s : Finset (Torus L)) (l : Finset (Torus n)) :=
  ((tape g b ∩ s) ∪ holes g l)ᶜ
def boundedRel (ε x y : ℝ) := (1-ε)*y ≤ x ∧ x ≤ (1+ε)*y

def outputSites (g : Mesh L n h) (f : Frame d n) (i : Torus n) :=
  layers (vertex g i) ∪ original (f.ringSet i)

def Protects (g : Mesh L n h) (f : Frame d n) (i : Torus n)
    (b : Bool) (ε η : ℝ) (P : Alg (doubled d)) :=
  P.PosSemidef ∧ Supported (doubled d) (outputSites g f i) P ∧
  ∀ (side : Bool) (T : Alg d), Supported d (retained g side (vertex g i) ∅) T →
    boundedRel (if side = b then ε else η)
      (quad P (drawn d side (vertex g i) T)) (quad (f.patch i) T)

def Oriented (g : Mesh L n h) (f : Frame d n) (ε η : ℝ) :=
  ∀ i b, ∃ P, Protects g f i b ε η P

abbrev Label := Fin (10000+1)

def blockSites (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) (a : GroupIdx n) :=
  (members hn a).toFinset.biUnion (outputSites g f)
def sourceBlock (f : Frame d n) (hn : 100 ∣ n) (a : GroupIdx n) :=
  ((members hn a).map f.patch).prod

def registers {I : Type} (b : Bool) (A : I → I → Alg (doubled d)) (i j : I) :=
  if b then A j i else A i j

def RawBlock (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) (a : GroupIdx n)
    (z : ℝ) (A : Label → Label → Alg (doubled d)) :=
  (∀ i j, (A i j).PosSemidef ∧ Supported (doubled d) (blockSites g f hn a) (A i j)) ∧
  ∀ b i T, Supported d (retained g b (region g hn a) (singleLoss hn a i)) T →
    boundedRel z (∑ j, quad (registers b A i j) (drawn d b (region g hn a) T))
      ((((10000:ℝ)+1)⁻¹) * quad (sourceBlock f hn a) T)

def ExactBlock (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) (a : GroupIdx n)
    (δ : ℝ) (A : RecIdx → RecIdx → Alg (doubled d)) :=
  (∀ i j, (A i j).PosSemidef ∧ Supported (doubled d) (blockSites g f hn a) (A i j)) ∧
  (∀ b i T, Supported d (retained g b (region g hn a) (lostGroup hn a i)) T →
    (∑ j, quad (registers b A i j) (drawn d b (region g hn a) T)) =
      unitLaw δ i * quad (sourceBlock f hn a) T) ∧
  ∀ T, Supported d (region g hn a)ᶜ T →
    (∑ i, ∑ j, quad (A i j) (drawn d false ∅ T)) = quad (sourceBlock f hn a) T

def recordK (m : ℕ) : ℝ := (m:ℝ)*2^(m-1)*price m

/- Lane B, junction. (35) with the relative perturbation estimate,
   then the two exact sectors on each side, then the one-block
   replacement identities. No accuracy estimate for transport here. -/
def Records (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) :=
  ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → price 10000*ε ≤ 1 → price 10000*η ≤ 1 →
    Oriented g f ε η → ∀ a, ∃ A, RawBlock g f hn a (recordK 10000*ε) A

def Flags (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) :=
  ∀ z : ℝ, 0 ≤ z → z < 1/8 → ∀ a, (∃ A, RawBlock g f hn a z A) →
    ∃ A, ExactBlock g f hn a (4*z) A

def Replace (g : Mesh L n h) (f : Frame d n) (hn : 100 ∣ n) :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → (∀ a, ∃ A, ExactBlock g f hn a δ A) → Displays g hn δ f.ω


/- §10, (23)–(25). A cut is centred between lattice sites.
   Using periodic integer distances to the next site changes either
   coordinate by at most one. Keep one fixed rounding throughout. -/
structure Axes (S : Type) where
  active : Finset S
  R : S → ℕ
  d : S → ℕ

def chart (g : Mesh L n h) (f : Frame d n) (i : Torus n) : Axes (Torus L) where
  active := patchSites g f i
  R x := torusDist (corner g i) x
  d x := min (cycleDist (corner g i).1 x.1) (cycleDist (corner g i).2 x.2)

variable {S : Type} [Fintype S] [DecidableEq S]

def fourBalls (a : Axes S) (r j : ℕ) : Finset S :=
  a.active.filter fun x => a.R x ≤ r+j ∧ r ≤ a.R x + j ∧ a.d x ≤ j

def allowed (a : Axes S) (r j : ℕ) : Finset S :=
  a.active.filter fun x => a.R x ≤ r+j ∧ a.d x ≤ j

def offset (u v : ℕ) := (u-v)+(v-u)

def slab (a : Axes S) (r k u : ℕ) : Finset S :=
  a.active.filter fun x => 100*offset (a.R x) r ≤ u*(100*k+a.d x)

def farPatch (a : Axes S) (r k : ℕ) :=
  (slab a r k 5).filter fun x => k ≤ 8*a.d x

def nearPatch (a : Axes S) (r k : ℕ) :=
  a.active.filter fun x => 4*a.d x < 3*k ∧ offset (a.R x) r ≤ 3*k

def middle (a : Axes S) (r k : ℕ) (shorten : Bool) :=
  (slab a r k 1).filter fun x => shorten = false ∨ k ≤ a.d x

def advance (k j : ℕ) := 1000*(k+j+1)

inductive Trail (e : Sites S) (a : Axes S) (k : ℕ) : ℕ → Alg e → ℕ → Prop where
  | nil (s : ℕ) : Trail e a k s 1 s
  | cons {s j r : ℕ} {X Y : Alg e} (hj : k ≤ j)
      (hs : Supported e (allowed a s j) X) (hi : IsUnit X)
      (hx : ‖X‖ ≤ 2) (hy : ‖X⁻¹‖ ≤ 2)
      (tail : Trail e a k (s+advance k j) Y r) : Trail e a k s (X*Y) r

/- For (26) the left error is U (U_f U_n)†. The right factor is
   F_r on the first trials, F_circle on the later ones. -/
structure Trial (e : Sites S) where
  U : Alg e
  Uf : Alg e
  Un : Alg e
  Fr : Alg e
  Fo : Alg e

def leftRel {e : Sites S} (t : Trial e) := t.U * (t.Uf*t.Un)ᴴ
def trimmedF {e : Sites S} (t : Trial e) (h r : ℕ) :=
  if r ≤ 60*h then t.Fr else t.Fo

def branch {e : Sites S} (h r : ℕ) (t : Trial e) (P : Alg e) :=
  leftRel t * trimmedF t h r * P


/- §10, successful terms before the common exterior congruences.
   Finite nonnegative combinations retain the trial and its history. -/
inductive Pool {e : Sites S} (a : Axes S) (h k : ℕ) (T : ℕ → Trial e)
    (late : Bool) : Alg e → Prop where
  | empty : Pool a h k T late 0
  | win {r : ℕ} {P : Alg e} (history : Trail e a k (54*h) P r) (live : r ≤ 66*h)
      (which : late = decide (60*h < r)) :
      Pool a h k T late (branch h r (T r) P * (branch h r (T r) P)ᴴ)
  | plus {X Y} (left : Pool a h k T late X) (right : Pool a h k T late Y) :
      Pool a h k T late (X+Y)
  | scale {X} {t : ℝ} (cost : 0 ≤ t) (input : Pool a h k T late X) :
      Pool a h k T late (t • X)

structure Totals {e : Sites S} (a : Axes S) (h k : ℕ) (F : Alg e) (T : ℕ → Trial e)
    (ε : ℝ) (E L R : Alg e) : Prop where
  first : Pool a h k T false E
  second : Pool a h k T true L
  positive : E.PosSemidef ∧ L.PosSemidef ∧ R.PosSemidef
  exactSum : E+L+R = F*Fᴴ
  reached : lePSD (L+R) (Real.exp (-Real.sqrt h) • (F*Fᴴ))
  discarded : lePSD R (ε • (F*Fᴴ))


/- (7) and the single-ball version of (4). A finite weighted expansion:
   for fixed finite support, equal radii may be combined, and all radii
   at or above saturation may be placed at saturation. -/
inductive Expanded (e : Sites S) (s : ℕ → Finset S) (q : ℝ) : Alg e → ℝ → Prop where
  | single {X : Alg e} (j : ℕ) (hs : Supported e (s j) X) :
      Expanded e s q X (Real.exp (q*(j:ℝ))*‖X‖)
  | add {X Y : Alg e} {M N : ℝ} (left : Expanded e s q X M) (right : Expanded e s q Y N) :
      Expanded e s q (X+Y) (M+N)
  | relax {X : Alg e} {M N : ℝ} (term : Expanded e s q X M) (le : M ≤ N) :
      Expanded e s q X N


/- Lane B, junction. The input of the recovery is the actual marginal
   with the old physical registers retained in its extension. Its
   application is tested on the entire exterior. The first argument
   after b is the common product of the three isolated halves in (9). -/
def SingleOutput (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool)
    (G₀ Z : Alg d) (l u : ℝ) :=
  ∃ P : Alg (doubled d), P.PosSemidef ∧ Supported (doubled d) (outputSites g f i) P ∧
    ∀ (s : Bool) (X : Alg d), Supported d (retained g s (vertex g i) ∅) X →
      let x := quad P (drawn d s (vertex g i) X)
      let y := quad (G₀ * Z * G₀ᴴ) X
      if s = b then x = y else l*y ≤ x ∧ x ≤ u*y

abbrev JointSpace (j z y : ℕ) := (Fin j × Fin z) × Fin y
abbrev Repair (z y : ℕ) := Channel (Fin z) (Fin z × Fin y)

def withEntrance {j z y : ℕ} (R : Repair z y) (A : Op (JointSpace j z y)) :
    Op (JointSpace j z y) :=
  Matrix.of fun u v => R.act (Matrix.of fun m n => trOut A (u.1.1,m) (v.1.1,n))
    (u.1.2,u.2) (v.1.2,v.2)

def orderWindow (l u : ℝ) (A B : Op ι) := lePSD (l • B) A ∧ lePSD A (u • B)

structure Visible where
  j : ℕ
  z : ℕ
  y : ℕ
  actual : Op (JointSpace j z y)
  split : Op (JointSpace j z y)

/- (20), specialized to the separated weight (34). -/
def Correct (v : Visible) (ε : ℝ) :=
  ∃ R : Repair v.z v.y, Close ε (withEntrance R v.split) v.split

/- Lane B, junction. (30)–(31) and application after (34).
   This implication only needs the endpoint comparison for a given
   recovery. It keeps the reference in the application of the channel. -/
def Insertion (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool)
    (G₀ Z : Alg d) (v : Visible) :=
  v.actual.PosSemidef ∧ ∀ (R : Repair v.z v.y) (l u : ℝ), 0 ≤ l → 0 ≤ u →
    orderWindow l u (withEntrance R v.actual) v.actual → SingleOutput g f i b G₀ Z l u


/- (7), §11 after (34). A raised radius means the centre of the
   original ball stays fixed. Envelopes can include the other octants. -/
def around (a : Axes S) (x : S) (j : ℕ) :=
  a.active.filter fun y => offset (a.R y) (a.R x) ≤ j ∧ offset (a.d y) (a.d x) ≤ j

def inner (a : Axes S) (r k : ℕ) :=
  a.active.filter fun x => 100*a.R x + 6*(100*k+a.d x) < 100*r

def outer (a : Axes S) (r k : ℕ) :=
  a.active.filter fun x => 100*r + 6*(100*k+a.d x) < 100*a.R x

def probes (a : Axes S) (r k : ℕ) :=
  a.active.filter fun x => 100*offset (a.R x) r ≤ 2*(100*k+a.d x)+200

def atSite (a : Axes (Torus L)) (x : Torus L) (j : ℕ) :=
  a.active.filter fun y => torusDist x y ≤ j

def conjugates (a : Axes (Torus L)) (r k : ℕ) (V : Alg d) (C : ℝ) :=
  ∀ x ∈ probes a r k, ∀ j : ℕ, ∀ X : Alg d, Supported d (atSite a x j) X →
    ‖V⁻¹*X*V‖ ≤ Real.exp (C*((j:ℝ)+1))*‖X‖

def CollarSupport (a : Axes (Torus L)) (r k : ℕ) (V : Alg d) (C : ℝ) :=
  ∀ x ∈ probes a r k, ∀ j : ℕ, ∀ X : Alg d, Supported d (atSite a x j) X →
    Expanded d (around a x) 64 (V⁻¹*X*V) (Real.exp (C*((j:ℝ)+1))*‖X‖)


/- §10, (23)–(24). Positions on an edge in one octant. Group the
   bounded number of octants and root offsets at the same index.
   The assigned radius includes any displacement of the root. -/
inductive Track where
  | ray | rim | perimeter | low | high | link | direct
  deriving DecidableEq

def tracks : Finset Track := {.ray,.rim,.perimeter,.low,.high,.link,.direct}

def edgeWidth (k i : ℕ) := k + i/100

def radial (h r k i : ℕ) : Track → ℕ
  | .ray | .link => i
  | .rim => 40*h
  | .perimeter => 80*h
  | .low => r - edgeWidth k i
  | .high => r + edgeWidth k i
  | .direct => r

def transverse (k i : ℕ) : Track → ℕ
  | .ray => 0
  | .link => k
  | _ => i

def base (h i : ℕ) : Track → Prop
  | .ray => i ≤ 80*h
  | .rim => i ≤ 40*h
  | .perimeter => i ≤ 80*h
  | _ => False

def edge (h r k i : ℕ) (shorten : Bool) : Track → Prop
  | .low | .high => i ≤ 80*h ∧ (shorten = true → k ≤ i)
  | .link => shorten = true ∧ offset i r ≤ 2*k
  | .direct => shorten = true ∧ i ≤ k
  | _ => False

def envelope (a : Axes S) (R D s : ℕ) :=
  a.active.filter fun x => offset (a.R x) R ≤ s ∧ offset (a.d x) D ≤ s

def rootBall (a : Axes S) (h r k i : ℕ) (e : Track) :=
  envelope a (radial h r k i e) (transverse k i e)

def smallBall (k D s : ℕ) := 100000*s ≤ 100*k+D

def longSide (e : Track) := e = .low ∨ e = .high

def keepHat (k i s : ℕ) (b : Bool) (e : Track) :=
  smallBall k (transverse k i e) s ∧ (b = true → longSide e ∧ 2*k < i)

inductive Removal where
  | clean
  | circle
  | hat (shorten : Bool)
  | truncU (shorten : Bool)
  | averageU

def steep : Removal → Bool
  | .clean | .hat true => false
  | _ => true

/- For the near average, s denotes the radius *after* spreading
   the direct-cut letter by the retained far unitary. -/
def dropped (a : Axes S) (h r k i s : ℕ) (e : Track) : Removal → Prop
  | .clean => base h i e ∧ ¬(rootBall a h r k i e s ⊆ inner a r k ∨
                              rootBall a h r k i e s ⊆ outer a r k)
  | .circle => base h i e ∧ ¬Disjoint (rootBall a h r k i e s) (farPatch a r k)
  | .hat b => edge h r k i b e ∧ ¬keepHat k i s b e
  | .truncU b => edge h r k i b e ∧ ¬smallBall k (transverse k i e) s
  | .averageU => e = .direct ∧ 2*i < k ∧ ¬rootBall a h r k i e s ⊆ nearPatch a r k


/- Diagonal bounds are stated on a single edge in a single octant.
   Interchanging or reflecting coordinates just permutes the tests. -/
def diagonal (h r k i j : ℕ) (e : Track) :=
  radial h r k i e + transverse k i e = radial h r k j e + transverse k j e ∨
  radial h r k i e + transverse k j e = radial h r k j e + transverse k i e

def sparseTrack (h r k : ℕ) :=
  ∀ e : Track, ∀ i j, diagonal h r k i j e → offset i j ≤ 1

def sideCollar (a : Axes S) (r k : ℕ) (lo : Bool) :=
  (slab a r k 2).filter fun x =>
    (if lo then a.R x < r else r < a.R x) ∧
    offset (100*offset (a.R x) r) (100*k+a.d x)*10 ≤ 100*k+a.d x

def farSide (a : Axes S) (r k : ℕ) (b : Bool) :=
  if b then farPatch a r k else slab a r k 2

def farRoot (k i : ℕ) (b : Bool) (e : Track) :=
  b = false ∨ k ≤ 2*transverse k i e

/- The band collar and the left/right support consequences used in
   applying (5) and (7). The cut on B always uses b = false. -/
structure Layout (a : Axes S) (h r k : ℕ) : Prop where
  projections : sparseTrack h r k
  collars : ∀ i s b e, edge h r k i b e → keepHat k i s b e →
    rootBall a h r k i e s ⊆ sideCollar a r k (decide (e = .low)) ∧
    (b = true → ∀ x ∈ rootBall a h r k i e s, k < a.d x)
  far : ∀ i s b e, edge h r k i b e → smallBall k (transverse k i e) s →
    farRoot k i b e → rootBall a h r k i e s ⊆ farSide a r k b
  near : ∀ i s b e, edge h r k i b e → smallBall k (transverse k i e) s →
    ¬farRoot k i b e → b = true ∧ e = .direct ∧ 2*i < k ∧ 100*s ≤ k ∧
      rootBall a h r k i e s ⊆ nearPatch a r k


/- (4)–(7). Within an octant, add the bounded multiplicity of roots in
   the same bin. The price is the sum of norms before the similarities
   in the relative equation. In averageU it is measured after the
   single-ball expansion for the transported near generator. -/
abbrev Address := Track × ℕ

structure Drive (e : Sites S) where
  radii : ℝ → Finset ℕ
  sites : ℝ → ℕ → Finset Address
  priceAt : ℝ → ℕ → Address → ℝ
  letter : ℝ → ℕ → Address → Alg e
  path : ℝ → Alg e

def pathH {e : Sites S} (D : Drive e) (t : ℝ) :=
  ∑ s ∈ D.radii t, ∑ z ∈ D.sites t s, D.letter t s z

/- Fix the support rate before requesting a stronger rate on the
   initial radii. The number below is a fixed finite choice. -/
def ask (A : ℝ) := A+2000000000

structure CutFlow {e : Sites S} (a : Axes S) (h r k : ℕ) (w : Removal)
    (A B : ℝ) (X : Alg e) (D : Drive e) : Prop where
  initial : D.path 0 = 1
  terminal : D.path 1 = X
  unit : IsUnit X
  eqn : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt D.path (pathH D t * D.path t) t
  backwards : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun u => (D.path u)⁻¹)
    ((D.path t)⁻¹ * (-pathH D t)) t
  omitted : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
    dropped a h r k z.2 s z.1 w
  size : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
    D.priceAt t s z ≤ B*Real.exp (-ask A*(s:ℝ))

/- (7), or (4) for a unitary, on the actual root balls before
   re-centring. The price of one extra unit of radius at this
   fixed rate is absorbed in the coefficient A. -/
def Support {e : Sites S} (a : Axes S) (h r k : ℕ) (A : ℝ) (D : Drive e) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
    Expanded e (rootBall a h r k z.2 z.1) 14 (D.letter t s z)
      (Real.exp (A*((s:ℝ)+1))*D.priceAt t s z)

def Comparison {e : Sites S} (a : Axes S) (h r k : ℕ) (w : Removal)
    (A B : ℝ) (X : Alg e) :=
  ∃ D : Drive e, CutFlow a h r k w A B X D ∧ Support a h r k A D


/- PROOF §7 and (23). The hats are the right factors with the
   prescribed deletions. The hatted left unitary V is obtained by
   truncating U. Its retained far factor is taken on the left. -/
structure Auxiliary (e : Sites S) where
  V : Alg e
  FA : Alg e
  FB : Alg e
  HA : Alg e
  HB : Alg e
  GA : Alg e
  GB : Alg e
  GC : Alg e
  A0 : Alg e
  B0 : Alg e
  UB : Alg e

def rotation (U : Op ι) := U*Uᴴ = 1 ∧ Uᴴ*U = 1

structure SectorCuts {e : Sites S} (G₀ : Alg e) (T : Trial e) (m : Auxiliary e) : Prop where
  halves : G₀ = m.GA*m.GB*m.GC
  protectedSide : m.GA = m.FAᴴ*m.A0*T.Uᴴ
  otherSide : m.GB = m.UB*m.B0*m.FB
  restored : rotation T.U
  truncated : rotation m.V
  other : rotation m.UB
  far : rotation T.Uf
  near : rotation T.Un
  a : IsUnit m.HA
  b : IsUnit m.HB
  fr : IsUnit T.Fr

def shorter (h r : ℕ) := decide (60*h < r)

def perSite (a : Axes S) (h r k : ℕ) (b : Bool) (lo : Bool) (u : Finset S) :=
  ∀ i s e, edge h r k i b e → keepHat k i s b e → decide (e = .low) = lo →
    rootBall a h r k i e s ⊆ u

def paired {e : Sites S} (a : Axes S) (h r k : ℕ) (b : Bool) (X : Alg e) :=
  ∃ Y Z, X = Y*Z ∧
    (∀ u, perSite a h r k b true u → Supported e u Y) ∧
    (∀ u, perSite a h r k b false u → Supported e u Z)

/- Exact support for sublists of (5). It suffices to take the union of
   their assigned balls. For the retained filters the two lists split
   on opposite sides. Only the A list is shortened. -/
structure Sublists {e : Sites S} (a : Axes S) (h r k : ℕ) (T : Trial e) (m : Auxiliary e) : Prop where
  separate : ∃ Y Z, T.Fr = Y*Z ∧ Supported e (inner a r k) Y ∧ Supported e (outer a r k) Z
  omitFar : 60*h < r → Supported e (a.active \ farPatch a r k) T.Fo
  far : ∀ u, (∀ i s e, edge h r k i (shorter h r) e → smallBall k (transverse k i e) s →
    farRoot k i (shorter h r) e → rootBall a h r k i e s ⊆ u) → Supported e u T.Uf
  exactNear : r ≤ 60*h → T.Un = 1
  early : r ≤ 60*h → m.V = T.Uf
  hatA : paired a h r k (shorter h r) m.HA
  hatB : paired a h r k false m.HB

structure Lists {e : Sites S} (a : Axes S) (h r k : ℕ) (T : Trial e) (m : Auxiliary e)
    : Prop extends Sublists a h r k T m where
  near : Supported e (nearPatch a r k) T.Un

def unitDiff (F U V : Op ι) := F⁻¹ * (U*Vᴴ) * F

/- Each field requests (6) and the two single-letter estimates only.
   These use the same A and B. The near average is made after
   transport by the inverse partial far unitary. For the B comparison
   the last fixed conjugation is by Fr. No history is included here. -/
structure FilterEqs {e : Sites S} (a : Axes S) (h r k : ℕ) (A B : ℝ)
    (F : Alg e) (T : Trial e) (m : Auxiliary e) : Prop where
  clean : Comparison a h r k .clean A B (F⁻¹*T.Fr)
  circle : 60*h < r → Comparison a h r k .circle A B (F⁻¹*T.Fo)
  trunc : Comparison a h r k (.truncU (shorter h r)) A B (unitDiff F T.U m.V)
  hatA : Comparison a h r k (.hat (shorter h r)) A B (m.HA⁻¹*m.FA)
  hatB : Comparison a h r k (.hat false) A B (T.Fr⁻¹*(m.HB⁻¹*m.FB)*T.Fr)

structure Equations {e : Sites S} (a : Axes S) (h r k : ℕ) (A B : ℝ)
    (F : Alg e) (T : Trial e) (m : Auxiliary e)
    : Prop extends FilterEqs a h r k A B F T m where
  smear : 60*h < r → Comparison a h r k .averageU A B (unitDiff F m.V (T.Uf*T.Un))

/- (5), and (6) applied in each direction to the identity flow.
   An undeleted part and a sublist have their own partial paths. -/
structure Motion {e : Sites S} (H U : ℝ → Alg e) : Prop where
  start : U 0 = 1
  unit : ∀ t ∈ Set.Icc (0:ℝ) 1, rotation (U t)
  forwardEq : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt U (H t * U t) t
  reverseEq : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun u => (U u)⁻¹) (-((U t)⁻¹*H t)) t

structure Front (e : Sites S) where
  retained : ℝ → Alg e
  far : ℝ → Alg e
  near : ℝ → Alg e
  leftH : ℝ → Alg e
  rightH : ℝ → Alg e
  project : Alg e →ₗ[ℝ] Alg e
  radii : ℝ → Finset ℕ
  sites : ℝ → ℕ → Finset Address
  letters : ℝ → ℕ → Address → Alg e

def transported {e : Sites S} (p : Front e) (t : ℝ) :=
  (p.far t)⁻¹ * p.rightH t * p.far t

/- PROOF 362–363. Before projecting to the short region, (4)
   expands each transported near letter around its original
   direct-cut site. The total radius includes its initial radius. -/
structure FrontData {e : Sites S} (a : Axes S) (h r k : ℕ) (A B : ℝ) (F : Alg e)
    (T : Trial e) (m : Auxiliary e) (p : Front e) : Prop where
  whole : Motion (fun t => p.leftH t + p.rightH t) p.retained
  far : Motion p.leftH p.far
  near : Motion (fun t => p.project (transported p t)) p.near
  endpoints : p.retained 1 = m.V ∧ p.far 1 = T.Uf ∧ p.near 1 = T.Un
  bounded : ∃ M, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖p.project (transported p t)‖ ≤ M
  onto : ∀ X, Supported e (nearPatch a r k) (p.project X)
  fixed : ∀ X, Supported e (nearPatch a r k) X → p.project X = X
  contractive : ∀ X, ‖p.project X‖ ≤ ‖X‖
  total : ∀ t ∈ Set.Icc (0:ℝ) 1,
    transported p t = ∑ s ∈ p.radii t, ∑ z ∈ p.sites t s, p.letters t s z
  direct : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ p.radii t, ∀ z ∈ p.sites t s,
    z.1 = .direct ∧ 2*z.2 < k ∧
    Supported e (rootBall a h r k z.2 z.1 s) (p.letters t s z) ∧
    2*‖p.letters t s z‖ ≤ B*Real.exp (-(ask A+28)*(s:ℝ))
  spread : ∀ i : ℕ, ∀ X : Alg e, Supported e (fourBalls a r i) X →
    Expanded e (fourBalls a r) 14
      (F⁻¹ * (m.V*X*m.Vᴴ) * F) (Real.exp (A/16*((i:ℝ)+1))*‖X‖)

/- (7) for the four axis balls at the fixed rate 12. -/
def FourSupport {e : Sites S} (a : Axes S) (r : ℕ) (F : Alg e) (A : ℝ) :=
  ∀ i : ℕ, ∀ X : Alg e, Supported e (fourBalls a r i) X →
    Expanded e (fourBalls a r) 12 (F⁻¹*X*F) (Real.exp (A*((i:ℝ)+1))*‖X‖)


/- (25), (30). The clean comparison separates at the entire
   unshortened band. The actual success has identity on the
   protected middle and admits the displayed cancellation. -/
def before {e : Sites S} (T : Trial e) (h r : ℕ) (P : Alg e) :=
  T.Unᴴ*trimmedF T h r*P

def posSquare (X : Op ι) := X*Xᴴ

def pieceOf (a : Axes S) (r k : ℕ) (b lo : Bool) :=
  (sideCollar a r k lo).filter fun x => b = true → k < a.d x

def splitHat {e : Sites S} (a : Axes S) (r k : ℕ) (b : Bool) (X : Alg e) :=
  ∃ Y Z, X = Y*Z ∧ Supported e (pieceOf a r k b true) Y ∧
    Supported e (pieceOf a r k b false) Z

structure Placed {e : Sites S} (a : Axes S) (h r k : ℕ)
    (T : Trial e) (m : Auxiliary e) (P : Alg e) : Prop where
  early : r ≤ 60*h → before T h r P = T.Fr*P
  cancel : branch h r T P = T.U*before T h r P*T.Ufᴴ
  disjoint : Supported e (a.active \ middle a r k (shorter h r)) (before T h r P)
  clean : ∃ Y Z, T.Fr*P = Y*Z ∧ Supported e (inner a r k) Y ∧ Supported e (outer a r k) Z
  inside : Supported e (inner a r k ∪ outer a r k) (T.Fr*P)
  gap : Disjoint (inner a r k ∪ outer a r k) (slab a r k 2)
  ends : Disjoint (sideCollar a r k true) (sideCollar a r k false)
  protectedHats : splitHat a r k (shorter h r) m.HA
  restoredHats : splitHat a r k false m.HB


/- (31)–(32). The A comparison is made on the full transpose of
   the input of the positive contraction, with identity padding.
   The B comparison includes the unaltered history. -/
def fullInput (V X : Op ι) := (V*posSquare X*Vᴴ)ᵀ
def bracketB (V X : Op ι) := V*posSquare X*Vᴴ

def trialLo (h r : ℕ) (ε costLog : ℝ) :=
  if r ≤ 60*h then 1-ε else Real.exp (-costLog)
def trialHi (h r : ℕ) (ε costLog : ℝ) :=
  if r ≤ 60*h then 1+ε else Real.exp costLog

structure CutTests {e : Sites S} (h r : ℕ) (T : Trial e) (m : Auxiliary e) (P : Alg e)
    (ε costLog : ℝ) : Prop where
  first : orderWindow (trialLo h r ε costLog) (trialHi h r ε costLog)
    (fullInput m.A0 m.FA) (fullInput m.A0 m.HA)
  clean : orderWindow (trialLo h r ε costLog) (trialHi h r ε costLog)
    (posSquare (before T h r P)) (posSquare (T.Fr*P))
  second : Close ε (bracketB m.FB (T.Fr*P)) (bracketB m.HB (T.Fr*P))


/- §§7–8 and (34). A junction band, with isolated ends, a possibly
   shortened protected part and an unshortened opposite part. -/
def bandSites (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool) (r k : ℕ) :=
  let a := chart g f i
  (middle a r k (shorter h r) ∩ tape g (!b)) ∪ (middle a r k false ∩ tape g b)

def quadrant (o x : Torus L) :=
  (decide (forward o.1 x.1 ≤ forward x.1 o.1),decide (forward o.2 x.2 ≤ forward x.2 o.2))

abbrev VisibleOp (v : Visible) := Op (JointSpace v.j v.z v.y)

def legZ (v : Visible) (X : Op (Fin v.z)) : VisibleOp v :=
  ((1 : Op (Fin v.j)) ⊗ₖ X) ⊗ₖ (1 : Op (Fin v.y))

def fillExit (v : Visible) (X : VisibleOp v) : VisibleOp v :=
  trOut X ⊗ₖ (1 : Op (Fin v.y))

structure BandModel (d : Sites (Torus L)) (Z : Finset (Torus L)) (v : Visible) where
  coord : Fin v.z ≃ Piece d Z
  interaction : Interaction d
  K : Op (Fin v.z)
  entrance : Op (Fin v.j × Fin v.z)
  exit : Op (Fin v.z × Fin v.y)

variable {Z : Finset (Torus L)} {v : Visible}

def onSheet (m : BandModel d Z v) (T : Op (Fin v.z)) :=
  embed d Z (Matrix.reindex m.coord m.coord T)

def Dl (m : BandModel d Z v) : VisibleOp v := m.entrance ⊗ₖ (1 : Op (Fin v.y))
def Dr (m : BandModel d Z v) : VisibleOp v :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then m.exit (i.1.2,i.2) (j.1.2,j.2) else 0

def fourChoices (m : BandModel d Z v) (X : VisibleOp v) :=
  X = Dl m*Dr m ∨ X = Dl m*fillExit v (Dr m) ∨ X = Dr m ∨ X = fillExit v (Dr m)

def confined (m : BandModel d Z v) (D : VisibleOp v) (s : Finset (Torus L)) :=
  ∀ X : Op (Fin v.z), Supported d sᶜ (onSheet m X) → Commute D (legZ v X)

/- The constant H dominates the microscopic bounds after incorporating
   beta into the local interactions. The entrance dimension is free. -/
structure BandForm (a : Axes (Torus L)) (o : Torus L) (h r k : ℕ) (H : ℝ)
    (m : BandModel d Z v) : Prop where
  inhabited : 0 < v.j ∧ 0 < v.z ∧ 0 < v.y
  localK : Sheet ⌈H⌉₊ H H ⌈H⌉₊ m.interaction
  sectors : ∀ p, m.interaction.supp p ⊆ Z ∧ ∀ x ∈ m.interaction.supp p,
    ∀ y ∈ m.interaction.supp p, quadrant o x = quadrant o y
  isolated : m.K.IsHermitian ∧ onSheet m m.K = energy m.interaction
  left : (Dl m).PosDef ∧ confined m (Dl m) (sideCollar a r k false)
  right : (Dr m).PosDef ∧ confined m (Dr m) (sideCollar a r k true)
  faithful : ∀ X, fourChoices m X → X.PosDef
  condition : ‖fillExit v (Dr m)‖ * ‖(fillExit v (Dr m))⁻¹‖ ≤ Real.exp (H*(h:ℝ)^2)
  separated : v.split = legZ v (boltz (1/2) m.K) * (Dl m*Dr m) * (legZ v (boltz (1/2) m.K))ᴴ
  pos : v.split.PosSemidef

def unitTests (g : Mesh L n h) (a : Axes (Torus L)) (H : ℝ) (m : BandModel d Z v) :=
  ∀ D, fourChoices m D → ∀ (x : Torus L) (j : ℕ) (b : Bool) (U : Op (Fin v.z)),
    rotation U → Supported d (atSite a x j ∩ tape g b) (onSheet m U) →
    orderWindow (Real.exp (-H*((j:ℝ)+1))) (Real.exp (H*((j:ℝ)+1)))
      (legZ v U * D * (legZ v U)ᴴ) D

/- Equivalent order form of (11). Quantifying over every T also
   supplies the adjoint comparison. -/
def jointTests (a : Axes (Torus L)) (H : ℝ) (m : BandModel d Z v) :=
  ∀ D, fourChoices m D → ∀ (x : Torus L) (j : ℕ) (T : Op (Fin v.z)),
    Supported d (atSite a x j) (onSheet m T) →
    lePSD (legZ v T * D * (legZ v T)ᴴ) ((Real.exp (H*((j:ℝ)+1))*‖T‖)^2 • D)

def Bands (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool) (r k : ℕ) (H : ℝ) :=
  ∀ (v : Visible) (m : BandModel d (bandSites g f i b r k) v),
    BandForm (chart g f i) (corner g i) h r k H m →
    unitTests g (chart g f i) H m → jointTests (chart g f i) (8*H) m

def Correction (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool) (r k : ℕ)
    (H ε : ℝ) :=
  ∀ (v : Visible) (m : BandModel d (bandSites g f i b r k) v),
    BandForm (chart g f i) (corner g i) h r k H m →
    jointTests (chart g f i) (8*H) m → Correct v ε


/- Lane B, junction. (31)–(34), only the multiplication of the
   three order intervals through insertion and the positive maps.
   The comparison arguments on the input side are independent of
   the correction channel on the output side. -/
def Marginals {e : Sites S} (h r : ℕ) (T : Trial e) (m : Auxiliary e) (P : Alg e)
    (v : Visible) :=
  ∀ ε v₀ : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ v₀ → CutTests h r T m P ε v₀ →
    orderWindow ((trialLo h r ε v₀)^2*(1-ε)) ((trialHi h r ε v₀)^2*(1+ε))
      v.actual v.split

/- Lane B, junction. The single branch with the same reference
   in the insertion and the marginal comparison. The band witness
   is the factorization (34), including the separate unitary tests
   before averaging. The hypothesis on P is (25), with its norm
   cost and the off-axis estimate made explicit. -/
def SingleBranch (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool) (r k : ℕ)
    (A H : ℝ) (G₀ : Alg d) (T : Trial d) (m : Auxiliary d) :=
  let a := chart g f i
  ∀ P, Trail d a k (54*h) P r → IsUnit P →
    ‖P‖ ≤ Real.exp ((r:ℝ)-54*h) → ‖P⁻¹‖ ≤ Real.exp ((r:ℝ)-54*h) →
    Placed a h r k T m P → conjugates a r k (T.Fr*P) (A+64) →
    ∃ (v : Visible) (M : BandModel d (bandSites g f i b r k) v),
      Insertion g f i b G₀ (posSquare (branch h r T P)) v ∧ Marginals h r T m P v ∧
      BandForm a (corner g i) h r k H M ∧ unitTests g a H M

/- Uniformity is over both orientations of the same patch. Neither
   the relative endpoint estimates nor the order comparisons of
   the successful trials occur as premises. -/
structure LocalData (g : Mesh L n h) (f : Frame d n) (i : Torus n) (b : Bool)
    (r k : ℕ) (A B H δ : ℝ) (G₀ F : Alg d) (T : Trial d) (m : Auxiliary d) : Prop where
  sector : SectorCuts G₀ T m
  retained : Sublists (chart g f i) h r k T m
  filters : FilterEqs (chart g f i) h r k A B F T m
  split : 60*h < r → ∃ p, FrontData (chart g f i) h r k A B F T m p
  axes : FourSupport (chart g f i) r F A
  collar : CollarSupport (chart g f i) r k T.Fr A
  bands : Bands g f i b r k H
  correct : Correction g f i b r k H δ
  traced : SingleBranch g f i b r k A H G₀ T m

def LocalCuts (g : Mesh L n h) (f : Frame d n) (k : ℕ) (A B H δ : ℝ) :=
  ∀ i, ∃ G₀ F, IsUnit F ∧ f.patch i = G₀*(F*Fᴴ)*G₀ᴴ ∧
    ∀ b : Bool, ∃ T : ℕ → Trial d, ∀ r : ℕ, 54*h ≤ r → r ≤ 66*h →
      Layout (chart g f i) h r k → ∃ m, LocalData g f i b r k A B H δ G₀ F (T r) m

/- §11 of PROOF. All constants are fixed before D, p, h and L.
   The error in (20) is at the junction width. The small geometric
   series and the double exponential are the two terms in (8).
   The cap for the number and size of rectangles is arbitrary but
   fixed. The shared witness f is the realization of (9). -/
def junctionWidth (h : ℕ) := ⌈Real.sqrt (Real.log (10+(h:ℝ)))⌉₊

def correctionErr (Q q : ℝ) (k : ℕ) := Q*Real.exp (-q*(k:ℝ))

structure FrameInputs (g : Mesh L n h) (W : Alg d) (f : Frame d n)
    (t : PerRates) (m : ℕ) (θ C c A B H Q q : ℝ) : Prop where
  perimeter : Perimeter t h f
  exterior : Exterior g W f C
  islands : Islands h m W f θ C c
  records : Records g f (dvd_trans (by decide : 100 ∣ 200) g.even)
  flags : Flags g f (dvd_trans (by decide : 100 ∣ 200) g.even)
  replace : Replace g f (dvd_trans (by decide : 100 ∣ 200) g.even)
  localCuts : LocalCuts g f (junctionWidth h) A B H (correctionErr Q q (junctionWidth h))

structure Inputs : Prop where
  grid : Grid
  realize : ∀ (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ), 0 < β → ∀ (m : ℕ) (C₀ : ℝ), 1 ≤ C₀ →
    ∃ (C c A B H Q q : ℝ) (t : PerRates) (n₀ : ℕ), C₀ ≤ C ∧ 0 < c ∧ 0 ≤ A ∧
      1 ≤ B ∧ 1 ≤ H ∧ 0 ≤ Q ∧ 0 < q ∧
      ∀ᶠ h : ℕ in atTop, ∀ L : ℕ, n₀*h ≤ L → ∀ (n : ℕ) (g : Mesh L n h)
        (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
        ∃ f : Frame e n, FrameInputs g (G β (energy F)) f t m (theta d₀ r J z β) C c A B H Q q

end TwoD.J
