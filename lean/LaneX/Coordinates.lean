import LaneX.Three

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


open TwoD.J (JointSpace)
set_option maxHeartbeats 560000
variable {Z Y : Finset S}
abbrev JZ (d : Sites S) (Z Y : Finset S) := Label d (Z ∪ Y)ᶜ × Label d Z
abbrev ZY (d : Sites S) (Z Y : Finset S) := Label d Z × Label d Y

def basePt (d : Sites S) (s : Finset S) : Label d s := ⟨0,size_positive d s⟩

def encodeOp (hd : Disjoint Z Y) (X : Alg d) := inBasis (split3 d hd) X

def entranceOp (Z Y : Finset S) (X : Alg d) : Op (JZ d Z Y) :=
  let g : JZ d Z Y → Config d := fun x => decode3 (Z := Z) (Y := Y) (x,basePt d Y)
  X.submatrix g g

def exitOp (Z Y : Finset S) (X : Alg d) : Op (ZY d Z Y) :=
  let g : ZY d Z Y → Config d := fun x => decode3 (Z := Z) (Y := Y) ((basePt d (Z ∪ Y)ᶜ,x.1),x.2)
  X.submatrix g g

def middleOp (Z : Finset S) (X : Alg d) : Op (Label d Z) :=
  X.submatrix (extendCfg Z ∘ partLabel d Z) (extendCfg Z ∘ partLabel d Z)

theorem encode_entry (hd : Disjoint Z Y) (X : Alg d) (x y : Triple d Z Y) :
    encodeOp hd X x y = X (decode3 x) (decode3 y) := rfl

theorem entrance_eq (hd : Disjoint Z Y) {X : Alg d} (hx : Supported d Yᶜ X) :
    encodeOp hd X = liftR (Label d Y) (entranceOp Z Y X) := by
  obtain ⟨B,rfl⟩ := hx
  have he (x : Triple d Z Y) :
      restrictCfg Yᶜ (decode3 x) =
        restrictCfg Yᶜ (decode3 (Z := Z) (Y := Y) (x.1,basePt d Y)) := by
    rw [← restrict_eq]
    simpa only [Finset.mem_compl] using
      (untilY hd x (x.1,basePt d Y)).mpr rfl
  ext x y
  rw [encode_entry,embed_out,liftR,kroneckerMap_apply,Matrix.one_apply]
  dsimp only [entranceOp,submatrix_apply]
  rw [embed_out]
  simp only [Finset.mem_compl,not_not,atY_eq hd,he x,he y,ite_true]
  split <;> simp

theorem exit_eq (hd : Disjoint Z Y) {X : Alg d} (hx : Supported d (Z ∪ Y) X)
    (x y : Triple d Z Y) :
    encodeOp hd X x y = if x.1.1 = y.1.1 then exitOp Z Y X (x.1.2,x.2) (y.1.2,y.2) else 0 := by
  obtain ⟨B,rfl⟩ := hx
  have he (x : Triple d Z Y) :
      restrictCfg (Z ∪ Y) (decode3 x) = restrictCfg (Z ∪ Y)
        (decode3 (Z := Z) (Y := Y) ((basePt d (Z ∪ Y)ᶜ,x.1.2),x.2)) := by
    rw [← restrict_eq,atZY_eq hd]
    exact ⟨rfl,rfl⟩
  have ht (x y : Triple d Z Y) : (∀ i ∉ Z ∪ Y, decode3 x i = decode3 y i) ↔ x.1.1 = y.1.1 := by
    simpa only [Finset.mem_compl] using atJ_eq x y
  simp only [encode_entry,embed_out,ht,he x,he y]
  dsimp only [exitOp,submatrix_apply]
  simp only [embed_out,ht,ite_true]

theorem encode_middle (hd : Disjoint Z Y) (B : Op (Label d Z)) :
    encodeOp hd (embed d Z (Matrix.reindex (partLabel d Z) (partLabel d Z) B)) =
      ((1 : Op (Label d (Z ∪ Y)ᶜ)) ⊗ₖ B) ⊗ₖ (1 : Op (Label d Y)) := by
  ext x y
  simp only [encode_entry,embed_out,nearY hd,atZ,atZ]
  simp only [Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply,kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp_all

theorem middle_read {X : Alg d} (hx : Supported d Z X) :
    embed d Z (Matrix.reindex (partLabel d Z) (partLabel d Z) (middleOp Z X)) = X := by
  obtain ⟨B,rfl⟩ := hx
  congr 1
  ext x y
  simp [middleOp,embed_entry]

theorem encode_mul (hd : Disjoint Z Y) (X U : Alg d) :
    encodeOp hd (X*U) = encodeOp hd X * encodeOp hd U := inBasis_mul ..

theorem encode_one (d : Sites S) (hd : Disjoint Z Y) : encodeOp hd (1 : Alg d) = 1 :=
  inBasis_one ..

theorem encode_amp (hd : Disjoint Z Y) (X U : Alg d) :
    encodeOp hd (amp X U) = amp (encodeOp hd X) (encodeOp hd U) := by
  rw [amp,encode_mul,encode_mul,amp]; rfl

end TwoD.X
