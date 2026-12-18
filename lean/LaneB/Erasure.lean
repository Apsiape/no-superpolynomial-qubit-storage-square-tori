import LaneB.Sides
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def selectSome (p : κ → Option ι) : Matrix κ ι ℂ := Matrix.of fun i j =>
  if p i = some j then 1 else 0

def sector (p : κ → Option ι) (X : Op ι) := selectSome p * X * (selectSome p)ᴴ

theorem sector_pos (p : κ → Option ι) {X : Op ι} (hx : 0 ≤ X) : 0 ≤ sector p X :=
  (hx.posSemidef.mul_mul_conjTranspose_same _).nonneg

def atSome (X : Op ι) : Option ι → Option ι → ℂ
  | some i, some j => X i j
  | _, _ => 0

theorem sector_entry (p : κ → Option ι) (X : Op ι) (i j : κ) :
    sector p X i j = atSome X (p i) (p j) := by
  cases hi : p i <;> cases hj : p j <;>
    simp [sector,selectSome,Matrix.mul_apply,hi,hj,atSome]

def survive (i : ι × Option κ) := i.2.map (fun a => (i.1,a))

def erased (i : ι × Option κ) : Option ι :=
  match i.2 with
  | none => some i.1
  | some _ => none

def flagSide (A : Op (ι × κ)) (D : Op ι) :=
  sector survive A + sector (erased (κ := κ)) D

def bothSlot (i : ι × (Option κ × Option τ)) : Option (ι × (κ × τ)) :=
  match i.2 with
  | (some a,some b) => some (i.1,a,b)
  | _ => none

def xSlot (i : ι × (Option κ × Option τ)) : Option (ι × κ) :=
  match i.2 with
  | (some a,none) => some (i.1,a)
  | _ => none

def ySlot (i : ι × (Option κ × Option τ)) : Option (ι × τ) :=
  match i.2 with
  | (none,some b) => some (i.1,b)
  | _ => none

def noSlot (i : ι × (Option κ × Option τ)) : Option ι :=
  match i.2 with
  | (none,none) => some i.1
  | _ => none

def joinFlags (S : Op (ι × (κ × τ))) (A : Op (ι × κ)) (B : Op (ι × τ)) (D : Op ι) :
    Op (ι × (Option κ × Option τ)) :=
  sector bothSlot S + sector xSlot A + sector ySlot B + sector noSlot D

theorem joinFlags_pos {S : Op (ι × (κ × τ))} {A : Op (ι × κ)} {B : Op (ι × τ)} {D : Op ι}
    (hs : 0 ≤ S) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) : 0 ≤ joinFlags S A B D :=
  add_nonneg (add_nonneg (add_nonneg (sector_pos _ hs) (sector_pos _ ha)) (sector_pos _ hb))
    (sector_pos _ hd)

theorem joinFlags_x (S : Op (ι × (κ × τ))) (A : Op (ι × κ)) (B : Op (ι × τ)) (D : Op ι) :
    sideX (joinFlags S A B D) = flagSide (sideX S+A) (trOut B+D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;>
    simp [sideX_entry,Fintype.sum_option,joinFlags,flagSide,sector_entry,atSome,
      bothSlot,xSlot,ySlot,noSlot,survive,erased,trOut,add_comm]

theorem joinFlags_y (S : Op (ι × (κ × τ))) (A : Op (ι × κ)) (B : Op (ι × τ)) (D : Op ι) :
    sideY (joinFlags S A B D) = flagSide (sideY S+B) (trOut A+D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;>
    simp [sideY_entry,Fintype.sum_option,joinFlags,flagSide,sector_entry,atSome,
      bothSlot,xSlot,ySlot,noSlot,survive,erased,trOut,add_comm]

theorem flagSide_out (A : Op (ι × κ)) (D : Op ι) : trOut (flagSide A D) = trOut A + D := by
  ext i j
  simp [trOut,flagSide,Fintype.sum_option,sector_entry,atSome,survive,erased,add_comm]


end TwoD.B
