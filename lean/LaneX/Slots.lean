import LaneX.Shadows
import LaneB.Bands

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000

variable {r₁ s t w : Finset (Torus L)} {X Y : Alg e}

def ports (w t : Finset (Torus L)) := chosen true w t
def wire (e : Sites (Torus L)) (w : Finset (Torus L)) := install e true w
def vis (e : Sites (Torus L)) := wire e ∅
def hid (e : Sites (Torus L)) := wire e Finset.univ

def face (L : ℕ) := ports (L := L) ∅ Finset.univ
def rear (L : ℕ) := ports (L := L) Finset.univ Finset.univ

theorem port_mem (p : Slots L) :
    p ∈ ports w t ↔ p.2 ∈ t ∧ p.1 = decide (p.2 ∈ w) := by
  rw [ports,chosen_iff,route]
  simp only [Prod.ext_iff,and_true]
  by_cases h : p.2 ∈ w <;> simp [h]

theorem face_mem (p : Slots L) : p ∈ face L ↔ p.1 = false := by simp [face,port_mem]

theorem rear_mem (p : Slots L) : p ∈ rear L ↔ p.1 = true := by simp [rear,port_mem]

theorem face_rear (L : ℕ) : Disjoint (face L) (rear L) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact Bool.noConfusion ((face_mem p).mp h₁ |>.symm.trans ((rear_mem p).mp h₂))

theorem port_layers (w t : Finset (Torus L)) : ports w t ⊆ layers t := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((port_mem p).mp hp).1⟩

theorem wire_site (hx : Supported e s X) (w : Finset (Torus L)) :
    Supported (doubled e) (ports w s) (wire e w X) :=
  drawn_support hx true w

theorem wire_layers (hx : Supported e s X) (w : Finset (Torus L)) :
    Supported (doubled e) (layers s) (wire e w X) :=
  supported_mono (port_layers _ _) (wire_site hx w)

theorem vis_sup (X : Alg e) : Supported (doubled e) (face L) (vis e X) :=
  wire_site (one_support _ _) _

theorem hid_sup (X : Alg e) : Supported (doubled e) (rear L) (hid e X) :=
  wire_site (one_support _ _) _

theorem vis_hid (X Y : Alg e) : Commute (vis e X) (hid e Y) :=
  commute_of (vis_sup _) (hid_sup _) (face_rear _)

theorem wire_same (hx : Supported e s X) (he : ∀ x ∈ s, x ∈ w ↔ x ∈ t) :
    wire e w X = wire e t X := by
  obtain ⟨A,rfl⟩ := hx
  change drawn e true w _ = drawn e true t _
  ext i j
  rw [drawn_embed,drawn_embed,embed_out,embed_out]
  have h₁ : ports w s = ports t s := by
    ext p
    rw [port_mem,port_mem]
    exact and_congr_right fun hp => by simp only [he _ hp]
  have h₂ (i : Config (doubled e)) :
      unpick e true w s (restrictCfg (chosen true w s) i) =
      unpick e true t s (restrictCfg (chosen true t s) i) := by
    funext x
    change (i (route true w x.val) : Local e x.val) = i (route true t x.val)
    exact eq_of_heq (value_heq i (by simp only [route,he _ x.property]))
  rw [submatrix_apply,submatrix_apply,h₂,h₂]
  change chosen true w s = chosen true t s at h₁
  rw [h₁]

theorem wire_vis (hx : Supported e s X) (hd : Disjoint s w) :
    wire e w X = vis e X :=
  wire_same hx fun _ h => iff_of_false (Finset.disjoint_left.mp hd h) (Finset.notMem_empty _)

theorem wire_hid (hx : Supported e s X) (hs : s ⊆ w) :
    wire e w X = hid e X :=
  wire_same hx fun _ h => iff_of_true (hs h) (Finset.mem_univ _)

theorem wire_star (w : Finset (Torus L)) (X : Alg e) :
    wire e w Xᴴ = (wire e w X)ᴴ := drawn_adj .. 

theorem wire_scale (w : Finset (Torus L)) (a : ℝ) (X : Alg e) :
    wire e w (a • X) = a • wire e w X := drawn_scale ..

theorem wire_pos (w : Finset (Torus L)) (hx : 0 ≤ X) : 0 ≤ wire e w X :=
  by
    rw [← sqrt_gram X hx,map_mul,wire_star]
    exact (posSemidef_self_mul_conjTranspose _).nonneg

theorem wire_injective (e : Sites (Torus L)) (w : Finset (Torus L)) :
    Function.Injective (wire e w) := by
  intro X Y he
  change drawn e true w X = drawn e true w Y at he
  rw [drawn_mat,drawn_mat] at he
  let q := Classical.choice (config_ne e)
  ext i j
  have hi := congrArg (fun A : Alg (doubled e) =>
    A ((splitCfg e true w).symm (i,q)) ((splitCfg e true w).symm (j,q))) he
  simpa [liftR] using hi

theorem wire_le (w : Finset (Torus L)) : wire e w X ≤ wire e w Y ↔ X ≤ Y := by
  constructor
  · intro h
    let q := Classical.choice (config_ne e)
    rw [Matrix.le_iff] at h ⊢
    have h₁ := h.submatrix (fun i => (splitCfg e true w).symm (i,q))
    convert! h₁ using 1
    ext i j
    simp [wire,install_apply,drawn_mat,liftR]
  · intro h
    rw [← sub_nonneg,← map_sub]
    exact wire_pos w (sub_nonneg.mpr h)

theorem wire_univ (w : Finset (Torus L)) (X : Alg e) :
    Supported (doubled e) (ports w Finset.univ) (wire e w X) :=
  wire_site (one_support _ _) _

def uncover (e : Sites (Torus L)) (w : Finset (Torus L)) (X : Alg (doubled e)) :=
  Classical.choose (chosen_exists (b := true) (s := w) (t := Finset.univ)
    (keep_support (ports w Finset.univ) X))

theorem wire_uncover (w : Finset (Torus L)) (A : Alg (doubled e)) :
    wire e w (uncover e w A) = keep (doubled e) (ports w Finset.univ) A :=
  (Classical.choose_spec (chosen_exists (b := true) (s := w) (t := Finset.univ)
    (keep_support (ports w Finset.univ) A))).2

theorem wire_local (w : Finset (Torus L)) (hx : Supported (doubled e) (ports w t) (wire e w X)) :
    Supported e t X := by
  obtain ⟨T,ht,he⟩ := chosen_exists (b := true) (s := w) (t := t) hx
  exact wire_injective e w (show wire e w T = wire e w X from he) ▸ ht

end TwoD.X
