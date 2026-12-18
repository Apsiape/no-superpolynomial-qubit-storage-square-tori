import LaneB.CleanBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible} {m : BandModel e Z v}

theorem front_extent (ha : Axial a o) {x : Torus L} (hk : k ≤ h)
    (hr : r ≤ 66*h) (hx : x ∈ slab a r k 1) : torusDist o x ≤ 70*h := by
  have hd : a.d x ≤ a.R x := by rw [ha.depth,ha.radius,torusDist]; omega
  have hs := (Finset.mem_filter.mp hx).2
  rw [← ha.radius]
  unfold offset at hs
  omega

theorem band_size {g : Mesh L n h} {f : TwoD.J.Frame e n} (i : Torus n) (b : Bool)
    (hk : k ≤ h) (hr : r ≤ 66*h) : (bandSites g f i b r k).card ≤ (2*(70*h)+1)^2 := by
  have hd (x) (hx : x ∈ bandSites g f i b r k) : torusDist (corner g i) x ≤ 70*h := by
    apply front_extent (chart_axial g f i) hk hr
    rcases Finset.mem_union.mp hx with hx|hx <;>
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  let u (x : bandSites g f i b r k) :=
    (arc (70*h) (corner g i).1 x.val.1,arc (70*h) (corner g i).2 x.val.2)
  let p (x : bandSites g f i b r k) : Fin (2*(70*h)+1) × Fin (2*(70*h)+1) :=
    (⟨(u x).1,arc_le _ _ (le_trans (le_max_left _ _) (hd _ x.property))⟩,
      ⟨(u x).2,arc_le _ _ (le_trans (le_max_right _ _) (hd _ x.property))⟩)
  have hp : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    exact Prod.ext (arc_inj _ _ (congrArg (fun z => z.1.val) he))
      (arc_inj _ _ (congrArg (fun z => z.2.val) he))
  simpa [pow_two] using Fintype.card_le_of_injective p hp

theorem clean_energy {F : Interaction e} (hF : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    (hH : 1 ≤ H) (hc : cleanTerms F) (hs : ∀ i, F.supp i ⊆ Z) :
    ‖energy F‖ ≤ (Z.card:ℝ) * ⌈H⌉₊ * H := by
  let s := Z.biUnion (fun x => Finset.univ.filter fun i => x ∈ F.supp i)
  have he : energy F = ∑ i ∈ s, F.term i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    apply hc
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => hi (Finset.mem_biUnion.mpr
      ⟨x,hs i hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩))
  have hu : s.card ≤ Z.card * ⌈H⌉₊ := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (g := fun _ => ⌈H⌉₊) fun x _ => (hF.1 x).2).trans_eq
    rw [Finset.sum_const,smul_eq_mul]
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (hF.2 i).1)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (zero_le_one.trans hH)

end TwoD.B

