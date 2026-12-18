import LaneX.FrontPaths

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

set_option maxHeartbeats 1600000
variable {a : Axes S} {u k : ℕ} {E : ℝ → ℝ} {X Y : Alg d} {W : ChartTable d} {b : Bool}

def nearSites (W : ChartTable d) (k : ℕ) :=
  W.sites.filter fun z => z.1 = .direct ∧ 2*z.2 < k

def nearCharge (a : Axes S) (h u k : ℕ) (A B : ℝ) (Z : Finset Address)
    (V : Alg d) (M : Finset ℕ) (Y : ℕ → Address → Alg d) :=
  V = ∑ s ∈ M, ∑ z ∈ Z, Y s z ∧
  ∀ s ∈ M, ∀ z ∈ Z, Supported d (rootBall a h u k z.2 z.1 s) (Y s z) ∧
    2*‖Y s z‖ ≤ B*Real.exp (-(ask A+28)*s)

theorem transported_split (hw : Organized a h u k E (edgeTag h u k b) X W)
    (hl : Layout a h u k) (ha : 0 ≤ A) (hb : directCost E A ≤ B) :
    ∃ (M : ℝ → Finset ℕ) (Y : ℝ → ℕ → Address → Alg d), ∀ t ∈ Set.Icc (0:ℝ) 1,
      nearCharge a h u k A B (nearSites W k)
      (similarity (leftFlow (driveSum (farPart W k b)) t) (driveSum (nearPart W k b) t))
      (M t) (Y t) := by
  have he : ∀ s z, takeNear k b s z → z ∈ W.sites → z ∈ nearSites W k := by
    intro s z hp hz
    obtain ⟨_,h₁,h₂,_⟩ := hl.near _ _ _ _ (hw.tag z hz) hp.1 hp.2
    exact Finset.mem_filter.mpr ⟨hz,h₁,h₂⟩
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    direct_letters hw.list (table_growth (select_listed hw.list (takeFar k b)) ht).1
      ha hb (takeNear k b) (nearSites W k) (Finset.filter_subset _ _) he ht
  choose! M Y hy using ht
  exact ⟨M,Y,hy⟩

theorem spread_back (hw : Listed a h u k E W) (hs : Skew W)
    (hy : Growth a (pairCost E) Y) (hr : 16*frontRate E 14 ≤ A)
    (i : ℕ) (Z : Alg d) (hz : Supported d (fourBalls a u i) Z) :
    let V := endFlow (smallPart W k)
    Expanded d (fourBalls a u) 14 (Y⁻¹ * (V*Z*Vᴴ) * Y)
      (Real.exp (A/16*((i:ℝ)+1))*‖Z‖) := by
  let V := endFlow (smallPart W k)
  have hv : Growth a (growthCost E) V⁻¹ := (end_growth (select_listed hw (takeSmall k))).2
  have he : rotation V := spin_selected hw hs (takeSmall k)
  rw [four_envelope] at hz ⊢
  have hc := growth_weaken (growth_mul hv hy) (by norm_num : (1:ℝ) ≤ 14)
    (show frontRate E 14 ≤ A/16 by linarith) u 0 i Z hz
  rw [similarity_pair hv.unit hy.unit,similarity_apply,similarity_apply,
    show (V⁻¹)⁻¹ = V from Matrix.inv_eq_left_inv (inv_r (IsUnit.of_mul_eq_one _ he.1)),
    show V⁻¹ = Vᴴ from Matrix.inv_eq_left_inv he.2] at hc
  exact hc

theorem make_front (hw : Organized a h u k E (edgeTag h u k b) X W)
    (hs : Skew W) (hl : Layout a h u k)
    (hy : Growth a (pairCost E) Y) (ha : 0 ≤ A) (hb : directCost E A ≤ B)
    (hr : 16*frontRate E 14 ≤ A) {T : Trial d} {m : Auxiliary d}
    (hv : m.V = endFlow (smallPart W k)) (hf : T.Uf = endFlow (farPart W k b))
    (hn : T.Un = shortSpin W k b (nearPatch a u k)) :
    ∃ p, FrontData a h u k A B Y T m p := by
  let s := nearPatch a u k
  obtain ⟨M,Z,hZ⟩ := transported_split hw hl ha hb
  let p : Front d := {
    retained := leftFlow (driveSum (smallPart W k))
    far := leftFlow (driveSum (farPart W k b))
    near := leftFlow (shortPath W k b s)
    leftH := driveSum (farPart W k b)
    rightH := driveSum (nearPart W k b)
    project := (projectOnto d s).toLinearMap.restrictScalars ℝ
    radii := M
    sites := fun _ _ => nearSites W k
    letters := Z }
  refine ⟨p,?_,motion (drive_cont (select_listed hw.list (takeFar k b))) (skew_select hs _),
    motion (short_cont hw.list s b) (short_skew hw.list hs s b),⟨hv.symm,hf.symm,hn.symm⟩,
    ?_,project_support _,fun _ h => project_fixed h,project_norm _,fun t ht => (hZ t ht).1,?_,?_⟩
  · have hm := motion (drive_cont (select_listed hw.list (takeSmall k))) (skew_select hs _)
    change Motion (driveSum (smallPart W k)) p.retained at hm
    rw [small_split W k b] at hm
    exact hm
  · exact isCompact_Icc.exists_bound_of_continuousOn
      ((short_cont hw.list s b).continuousOn (s := Set.Icc (0:ℝ) 1))
  · intro t ht i hi z hz
    have h₁ : z.1 = .direct ∧ 2*z.2 < k := (Finset.mem_filter.mp hz).2
    exact ⟨h₁.1,h₁.2,(hZ t ht).2 i hi z hz⟩
  · rw [hv]
    exact spread_back hw.list hs hy hr

end TwoD.X
