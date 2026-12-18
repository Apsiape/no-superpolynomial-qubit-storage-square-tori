import LaneB.JointWindows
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

structure BandWindows (m : BandModel e Z v) (axes : Axes (Torus L)) (r k : ℕ) (H δ : ℝ) where
  other : Interaction e
  test : Alg e
  ht : test.IsHermitian
  hk : Sheet ⌈H⌉₊ H H ⌈H⌉₊ other
  w : Torus L → ℝ
  j : Torus L → ℕ
  c : ℝ
  a : ℝ
  q : ℝ
  p : ℝ
  R : ℝ
  M : ℝ
  u : ℝ
  C : ℝ
  g : ℝ
  n : ℕ
  hL : Commute (liftR (Fin v.y) (bandP m))
    (outerLink (Fin v.j) (boltz (1/2) (energy other)) (bandY m) (bandW m))
  hw : ∀ x, 0 ≤ w x
  hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy other)) (bandY m) (bandW m))
  hc : 0 < c
  hc' : 2*diskCost*c ≤ 1
  ha : 0 ≤ a
  hR : 0 ≤ R
  hq : 0 ≤ q
  hm : 0 ≤ M
  hp : 0 ≤ p
  he : a*R ≤ 1
  hb : PolarTests (energy other) test (bandY m) (bandW m) c
  h₁ : EchoWindow (energy m.interaction) (energy other) (bothSides (Fin v.j) (Fin v.y))
      (surround (Fin v.j) (bandW m)*liftR (Fin v.y) (bandP m)) a R M
  h₂ : EchoWindow (energy other) (energy m.interaction) (bothSides (Fin v.j) (Fin v.y))
      (liftR (Fin v.y) (external (Fin v.j) (bandY m))*liftR (Fin v.y) (bandP m)) a R M
  h₃ : LocalTrunc (energy m.interaction) (energy other) test (bandY m) (bandW m) a R
  h₄ : EchoWindow (energy m.interaction) (energy other) (external (Fin v.j))
      (external (Fin v.j) (bandY m)*bandP m) a R M
  h₅ : EchoWindow (energy other) (energy m.interaction) (external (Fin v.j))
      (external (Fin v.j) (bandY m)*bandP m) a R M
  hd : bandTol c (a*R) (Real.exp (2*M)) (2*M) q R < 1
  hu : 0 ≤ u
  hC : 1 ≤ C
  da : Driven w (energy m.interaction) u
  db : Driven w (energy other) u
  dh : Driven w (zLog (dressed (energy other) (bandY m))) u
  hV : FreeAt w (zPolar (dressed (energy other) (bandY m)))
  hn : modSpeed (energy m.interaction) (energy other) (zLog (dressed (energy other) (bandY m))) u + 1 ≤ 2^n
  hr : OuterRestore w (sideCollar axes r k false) (bandP m) C
  hg : (2+gramTol c (a*R) q R)*gramTol c (a*R) q R + collarSum e w j ⌈H⌉₊ H H ⌈H⌉₊ p ≤ g
  hsmall : (splitCost n u)^2*g ≤ 1/32
  hs' : 3*(relativeCost (4*Real.exp (2*M)) C (2*M) u*(2*g)) ≤ 1
  cost : let x := 3*(relativeCost (4*Real.exp (2*M)) C (2*M) u*(2*g))
         let y := 3*bandTol c (a*R) (Real.exp (2*M)) (2*M) q R
         x+y+x*y ≤ δ

theorem correct_relax {x y : ℝ} (hp : v.split.PosSemidef) (h : x ≤ y) (hc : TwoD.J.Correct v x) :
    TwoD.J.Correct v y := by
  obtain ⟨R,hl,hu⟩ := hc
  exact ⟨R,psd_iff.mpr ((smul_le_smul_of_nonneg_right
    (sub_le_sub_left h 1) hp.nonneg).trans (psd_iff.mp hl)),
    psd_iff.mpr ((psd_iff.mp hu).trans
      (smul_le_smul_of_nonneg_right (by linarith) hp.nonneg))⟩

set_option maxHeartbeats 900000 in
theorem correct_windows {δ : ℝ} (hf : BandForm a o h r k H m) (p : BandWindows m a r k H δ) :
    TwoD.J.Correct v δ := by
  obtain ⟨hp,hw,hy⟩ := band_pd hf
  obtain ⟨hwP,hyP⟩ := band_commutes hf
  refine correct_relax hf.pos p.cost (band_correct hf ?_)
  exact trial_windows hf.localK p.hk p.ht hy.isUnit hw.isUnit hp.isUnit hy.isHermitian
    hw.isHermitian (trace_root_eq _) p.hL p.hw p.hs hwP hyP p.hc p.hc' p.ha p.hR p.hq
    p.hm p.hp p.he p.hb p.h₁ p.h₂ p.h₃ p.h₄ p.h₅ p.hd p.hu p.hC p.da p.db p.dh p.hV
    p.hn p.hr (fun _ hs => bandP_free hf hs) p.hg p.hsmall p.hs'

theorem correction {n : ℕ} {g : Mesh L n h} {f : TwoD.J.Frame e n} {i : Torus n}
    {b : Bool} {δ : ℝ}
    (hw : ∀ (v : TwoD.J.Visible) (m : BandModel e (bandSites g f i b r k) v),
       BandForm (chart g f i) (corner g i) h r k H m →
       jointTests (chart g f i) (8*H) m →
       WindowTests (e := e) (bothSides (Fin v.j) (Fin v.y)) (paddedRight m*paddedLeft m) (8*H) →
       WindowTests (e := e) (bothSides (Fin v.j) (Fin v.y)) (paddedTrace m*paddedLeft m) (8*H) →
       WindowTests (e := e) (external (Fin v.j)) (external (Fin v.j) (bandY m)*bandP m) (8*H) →
       WindowTests (e := e) (liftC (Fin v.y)) (bandW m) (8*H) →
       WindowTests (e := e) (ContinuousLinearMap.id ℂ (Alg e)) (bandY m) (8*H) →
       Nonempty (BandWindows m (chart g f i) r k H δ)) :
    TwoD.J.Correction g f i b r k H δ := by
  intro v m hf ht
  obtain ⟨h1,h2,h3,h4,h5⟩ := joint_windows hf ht (band_active i b r k)
  obtain ⟨p⟩ := hw v m hf ht h1 h2 h3 h4 h5
  exact correct_windows hf p


end TwoD.B
