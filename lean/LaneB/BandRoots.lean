import LaneB.RootLift
import LaneB.BandInput
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def fromLeft (m : BandModel e Z v) := CFC.sqrt m.entrance

def fromRight (m : BandModel e Z v) := CFC.sqrt m.exit

def fromTrace (m : BandModel e Z v) := CFC.sqrt (trOut m.exit)

theorem exit_eq (m : BandModel e Z v) :
    Dr m = surround (Fin v.j) m.exit := by
  ext ⟨⟨i,x⟩,t⟩ ⟨⟨j,y⟩,s⟩
  change (if i = j then m.exit (x,t) (y,s) else 0) =
    (1 : Op (Fin v.j)) i j * m.exit (x,t) (y,s)
  simp [Matrix.one_apply,ite_mul]

theorem fill_eq (m : BandModel e Z v) :
    fillExit v (Dr m) = liftR (Fin v.y) (external (Fin v.j) (trOut m.exit)) := by
  rw [fillExit,exit_eq,surround_out]
  rfl

theorem ends_pd (hf : BandForm a o h r k H m) :
    m.entrance.PosDef ∧ m.exit.PosDef ∧ (trOut m.exit).PosDef := by
  let _ : Nonempty (Fin v.j) := ⟨⟨0,hf.inhabited.1⟩⟩
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  have ht := hf.faithful _ (Or.inr (Or.inr (Or.inr rfl)))
  have hr := hf.right.1
  rw [exit_eq] at hr
  rw [fill_eq] at ht
  have hh := lift_pd_back ht
  let i : Fin v.j := ⟨0,hf.inhabited.1⟩
  have hp := hh.submatrix (e := fun z => (i,z)) (fun _ _ ht => congrArg Prod.snd ht)
  have he : (external (Fin v.j) (trOut m.exit)).submatrix (fun z => (i,z)) (fun z => (i,z)) =
      trOut m.exit := by
    ext x y
    change (1 : Op (Fin v.j)) i i * trOut m.exit x y = _
    rw [Matrix.one_apply_eq,one_mul]
  rw [he] at hp
  exact ⟨lift_pd_back (κ := Fin v.y) hf.left.1,surround_pd_back hr,hp⟩

theorem ends_commute (hf : BandForm a o h r k H m) : Commute (Dl m) (Dr m) :=
  pos_commute hf.left.1 hf.right.1 (hf.faithful _ (Or.inl rfl))

theorem ends_sqrt (hf : BandForm a o h r k H m) :
    CFC.sqrt (Dl m) = liftR (Fin v.y) (fromLeft m) ∧
    CFC.sqrt (Dr m) = surround (Fin v.j) (fromRight m) ∧
    CFC.sqrt (fillExit v (Dr m)) =
      liftR (Fin v.y) (external (Fin v.j) (fromTrace m)) := by
  obtain ⟨hl,hr,ht⟩ := ends_pd hf
  have ht' := hf.faithful _ (Or.inr (Or.inr (Or.inr rfl)))
  rw [fill_eq] at ht'
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  refine ⟨root_lift _ hl.posSemidef.nonneg,?_,?_⟩
  · rw [exit_eq,root_surround _ hr.posSemidef.nonneg]
    rfl
  · rw [fill_eq,root_lift _ (lift_pd_back ht').posSemidef.nonneg,
      root_external _ ht.posSemidef.nonneg]
    rfl

theorem ends_trace (hf : BandForm a o h r k H m) :
    trOut (fromRight m*(fromRight m)ᴴ) = fromTrace m*(fromTrace m)ᴴ := by
  obtain ⟨hl,hr,ht⟩ := ends_pd hf
  rw [fromRight,fromTrace,sqrt_gram _ hr.posSemidef.nonneg,sqrt_gram _ ht.posSemidef.nonneg]

theorem ends_compatible (hf : BandForm a o h r k H m) :
    Commute (surround (Fin v.j) (fromRight m)) (liftR (Fin v.y) (fromLeft m)) ∧
    Commute (external (Fin v.j) (fromTrace m)) (fromLeft m) := by
  obtain ⟨hl,hr,ht⟩ := ends_pd hf
  have hu := ends_commute hf
  constructor
  · rw [← (ends_sqrt hf).1,← (ends_sqrt hf).2.1]
    exact (commute_roots hu).symm
  · rw [Dl,exit_eq] at hu
    change Commute (liftR (Fin v.y) m.entrance) _ at hu
    have hh := trace_commute hu
    rw [surround_out] at hh
    have hi := (commute_roots hh).symm
    rwa [root_external _ ht.posSemidef.nonneg] at hi

theorem gram_join (X Y : Op ι) : X*zGram Y * Xᴴ = zGram (X*Y) := by
  simp only [zGram,conjTranspose_mul,mul_assoc]

theorem leg_external (v : TwoD.J.Visible) (X : Op (Fin v.z)) :
    legZ v X = liftR (Fin v.y) (external (Fin v.j) X) := rfl

theorem ends_gram (hf : BandForm a o h r k H m) :
    v.split = zGram (liftR (Fin v.y) (external (Fin v.j) (boltz (1/2) m.K)) *
      (surround (Fin v.j) (fromRight m)*liftR (Fin v.y) (fromLeft m))) := by
  have hb := root_sandwich hf.left.1.posSemidef.nonneg hf.right.1.posSemidef.nonneg
    (ends_commute hf)
  rw [(ends_sqrt hf).1,(ends_sqrt hf).2.1] at hb
  rw [hf.separated,← hb,leg_external,gram_join]


end TwoD.B
