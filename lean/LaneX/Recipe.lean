import LaneX.Transport
import LaneX.Reduction

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 2000000
variable {a : Axes (Torus L)} {u k : ℕ} {E : ℝ → ℝ}
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool}

structure Budget (E : ℝ → ℝ) (A B : ℝ) : Prop where
  a : 0 ≤ A
  b : 1 ≤ B
  clean : pairCost E 14 ≤ A
  four : pairCost E 12 ≤ A
  site : pairCost E 64 ≤ A
  short : composeRate (growthCost E) (frontRate E) 14 ≤ A
  ha : composeRate (growthCost E) (fun q => q) 14 ≤ A
  hb : frontRate E 14 ≤ A
  back : 16*frontRate E 14 ≤ A
  rates : E (ask A) ≤ B
  direct : directCost E A ≤ B

theorem fixed_budget (E : ℝ → ℝ) : ∃ A B, Budget E A B := by
  let A := max 0 (max (pairCost E 14) (max (pairCost E 12) (max (pairCost E 64)
    (max (composeRate (growthCost E) (frontRate E) 14) (max
      (composeRate (growthCost E) (fun q => q) 14) (max (frontRate E 14) (16*frontRate E 14)))))))
  let B := max 1 (max (E (ask A)) (directCost E A))
  refine ⟨A,B,?_⟩
  constructor <;> simp only [B,A,le_max_iff,le_refl] <;> tauto

def chosenTrial (g : Mesh L n h) (F : Interaction e) (a : Axes (Torus L)) (i : Torus n)
    (b : Bool) (u k : ℕ) (M N : Alg e) (W : ChartTable e) : Trial e where
  U := zoneU F a u k (shorter h u) (sector g i (!b))
  Uf := endFlow (farPart W k (shorter h u))
  Un := shortSpin W k (shorter h u) (nearPatch a u k)
  Fr := M
  Fo := N

def chosenAux (g : Mesh L n h) (F : Interaction e) (a : Axes (Torus L)) (i : Torus n)
    (b : Bool) (u k : ℕ) (W : ChartTable e) (HA HB : Alg e) : Auxiliary e where
  V := endFlow (smallPart W k)
  FA := zoneF F a u k (shorter h u) (sector g i (!b))
  FB := zoneF F a u k false (sector g i b)
  HA := HA
  HB := HB
  GA := sectorG g F i (!b)
  GB := sectorG g F i b
  GC := middleG g F i
  A0 := zoneG F a u k (shorter h u) (sector g i (!b))
  B0 := zoneG F a u k false (sector g i b)
  UB := zoneU F a u k false (sector g i b)

structure Recipe (g : Mesh L n h) (F : Interaction e) (a : Axes (Torus L)) (i : Torus n)
    (b : Bool) (u k : ℕ) (E : ℝ → ℝ) (A B : ℝ) where
  M : Alg e
  N : Alg e
  W : ChartTable e
  HA : Alg e
  HB : Alg e
  filters : BaseFilters a h u k E A B (entire g F (sectors g e F) i) M N
  drive : Organized a h u k E (edgeTag h u k (shorter h u))
    (zoneU F a u k (shorter h u) (sector g i (!b))) W
  skew : Skew W
  first : Hat a h u k E (shorter h u) (sector g i (!b))
    (zoneF F a u k (shorter h u) (sector g i (!b))) HA
  second : Hat a h u k E false (sector g i b) (zoneF F a u k false (sector g i b)) HB

variable (R : Recipe g F a i b u k E A B)

def trialOf := chosenTrial g F a i b u k R.M R.N R.W
def auxOf := chosenAux g F a i b u k R.W R.HA R.HB

theorem make_recipe (hs : Sheet d₀ r J z F) (hl : Large d₀ r J z h)
    (hf : f.ringSet = margin g) (i : Torus n) (b : Bool) (hu : u ≤ 66*h)
    (hk : ⌈r⌉₊ < k) (hk' : k ≤ h) (hc : Budget (rateFun d₀ r J z) A B) :
    Nonempty (Recipe g F (chart g f i) i b u k (rateFun d₀ r J z) A B) := by
  obtain ⟨M,N,hM⟩ := base_filters hs hl hf i hu hk' hc.a hc.clean hc.rates
  obtain ⟨⟨W,hw,hs'⟩,⟨W₁,h₁,h₁'⟩⟩ := zone_tables hs hk
    (show sector g i (!b) ⊆ vertex g i from Finset.inter_subset_left) f u (shorter h u)
  obtain ⟨W₂,h₂,h₂'⟩ := (zone_tables hs hk
    (show sector g i b ⊆ vertex g i from Finset.inter_subset_left) f u false).2
  exact ⟨⟨M,N,W,hatFlow k (shorter h u) W₁,hatFlow k false W₂,hM,hw,hs',
    ⟨W₁,h₁,h₁',rfl⟩,⟨W₂,h₂,h₂',rfl⟩⟩⟩

theorem recipe_sectors : SectorCuts (boltz (1/2) (sectorsH g F i)) (trialOf R) (auxOf R) :=
  ⟨sector_halves g F i b,zone_half_rev ..,zone_half ..,zone_rotation ..,
    spin_selected R.drive.list R.skew _,zone_rotation ..,spin_selected R.drive.list R.skew _,
    (motion (short_cont R.drive.list _ _) (short_skew R.drive.list R.skew _ _)).unit 1
      (Set.right_mem_Icc.mpr zero_le_one),
    (hat_local R.first).2.1.unit,(hat_local R.second).2.1.unit,R.filters.reduced.unit⟩

theorem recipe_sublists (hl : Layout a h u k) :
    Sublists a h u k (trialOf R) (auxOf R) := by
  refine ⟨R.filters.split,fun _ => R.filters.misses,?_,?_,?_,
    hat_paired R.first hl,hat_paired R.second hl⟩
  · intro s hs
    exact selected_local R.drive.list (p := takeFar k (shorter h u))
      fun _ _ z hz hp => hs _ _ _ (R.drive.tag z hz) hp.1 hp.2
  · intro hu
    simp only [trialOf,chosenTrial,shorter,decide_eq_false (not_lt.mpr hu)]
    exact short_early .. 
  · intro hu
    simp only [auxOf,trialOf,chosenTrial,chosenAux,shorter,decide_eq_false (not_lt.mpr hu)]
    exact small_early ..

theorem recipe_eqs (hc : Budget E A B) :
    FilterEqs a h u k A B (entire g F (sectors g e F) i) (trialOf R) (auxOf R) :=
  ⟨R.filters.clean,fun _ => R.filters.circle,
    trunc_compare R.drive R.skew R.filters.full hc.a hc.short hc.rates,
    hat_compare_first R.first hc.a hc.ha hc.rates,
    hat_compare R.second R.filters.reduced hc.a hc.hb hc.rates⟩

theorem recipe_front (hc : Budget E A B) (hl : Layout a h u k) :
    ∃ p, FrontData a h u k A B (entire g F (sectors g e F) i) (trialOf R) (auxOf R) p :=
  make_front R.drive R.skew hl R.filters.full hc.a hc.direct hc.back rfl rfl rfl

end TwoD.X
