import LaneD.JointRange
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

structure PanelParts (p : Panel d) where
  U : Alg d
  G : Alg d
  unit : U ∈ unitary (Alg d)
  supp : Supported d p.region U
  core : Supported d p.patch G
  factor : p.L = U*G

variable {I : Type} {f : I → Panel d} {l : List I} {p : Panel d}

def panelWeight (w : PanelParts p) := (w.G * p.R) * (w.G * p.R)ᴴ

def rotations (w : ∀ i, PanelParts (f i)) (l : List I) :=
  (l.map (fun i => (w i).U)).prod

def weights (w : ∀ i, PanelParts (f i)) (l : List I) :=
  (l.map (fun i => panelWeight (w i))).prod

theorem supported_weight (w : PanelParts p) : Supported d p.region (panelWeight w) := by
  have h := sup_mul (supported_mono p.inside w.core) p.rs
  exact sup_mul h (sup_star h)

theorem comm_prod {A : Alg d} {u : Finset S} (ha : Supported d u A)
    {v : I → Alg d} (hv : ∀ i ∈ l, Supported d (f i).region (v i))
    (hd : ∀ i ∈ l, Disjoint u (f i).region) : Commute A (l.map v).prod := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    rw [List.forall_mem_cons] at hv hd
    rw [List.map_cons,List.prod_cons]
    exact ((supported_prod _ _ _ _ ha hv.1).2 hd.1).mul_right (ih hv.2 hd.2)

theorem rotations_unit (w : ∀ i, PanelParts (f i)) (l : List I) :
    rotations w l ∈ unitary (Alg d) := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih => exact Submonoid.mul_mem _ (w i).unit ih

def layerProduct (w : ∀ i, PanelParts (f i)) (l : List I) :=
  (l.map (fun i => (w i).G * (f i).R)).prod

theorem panel_comm_layer {u : Finset S} {A : Alg d} (ha : Supported d u A)
    (w : ∀ i, PanelParts (f i)) (hd : ∀ i ∈ l, Disjoint u (f i).region) :
    Commute A (layerProduct w l) :=
  comm_prod ha (fun i _ => sup_mul (supported_mono (f i).inside (w i).core) (f i).rs) hd

theorem layer_square (w : ∀ i, PanelParts (f i))
    (hd : l.Pairwise (fun i j => Disjoint (f i).region (f j).region)) :
    layerProduct w l * (layerProduct w l)ᴴ = weights w l := by
  induction l with
  | nil => change (1:Alg d) * (1:Alg d)ᴴ = 1;rw [conjTranspose_one,one_mul]
  | cons i l ih =>
    rw [List.pairwise_cons] at hd
    let T := (w i).G * (f i).R
    have ht : Supported d (f i).region T := sup_mul (supported_mono (f i).inside (w i).core) (f i).rs
    have h : Commute Tᴴ (weights w l) :=
      comm_prod (sup_star ht) (fun j _ => supported_weight (w j)) hd.1
    change T * layerProduct w l * (T * layerProduct w l)ᴴ = T*Tᴴ * weights w l
    rw [conjTranspose_mul,mul_assoc,← mul_assoc (layerProduct w l),ih hd.2,← h.eq,← mul_assoc T Tᴴ]

theorem dress_eq (w : ∀ i, PanelParts (f i)) {Z : Op (Config d × κ)}
    (hd : l.Pairwise (fun i j => Disjoint (f i).region (f j).region))
    (hz : ∀ i ∈ l, Outside (d := d) (f i).patch Z) :
    dressPanels f l Z = liftR κ (rotations w l) * Z * liftR κ (layerProduct w l) := by
  induction l with
  | nil =>
    change Z = liftR κ (1:Alg d) * Z * liftR κ (1:Alg d)
    rw [B.lift_one,one_mul,mul_one]
  | cons i l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.forall_mem_cons] at hz
    have hg := supported_mono (f i).inside (w i).core
    have h1 : Commute (w i).G (rotations w l) :=
      comm_prod hg (fun j _ => (w j).supp) hd.1
    have h2 := panel_comm_layer (f i).rs w hd.1
    rw [dressPanels,ih hd.2 hz.2,(w i).factor]
    change liftR κ ((w i).U * (w i).G) * _ * _ =
      liftR κ ((w i).U * rotations w l) * Z * liftR κ ((w i).G * (f i).R * layerProduct w l)
    rw [mul_assoc (w i).G,h2.eq]
    have hh : Commute (liftR κ (w i).G) (liftR κ (rotations w l)) := by
      change _ * _ = _ * _
      rw [← lift_mul,← lift_mul,h1.eq]
    simp only [lift_mul,mul_assoc]
    rw [← mul_assoc (liftR κ (w i).G),hh.eq,mul_assoc,← mul_assoc (liftR κ (w i).G) Z,
      (hz.1 _ (w i).core).eq,mul_assoc]

end TwoD.D
