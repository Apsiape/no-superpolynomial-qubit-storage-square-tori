import LaneD.DoubleCut
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

open Real
variable {H U F R : Op ι} {W s T p₀ B₀ : ℝ} {S : Op ((ι × κ) × ι)}

theorem duplicate_restore (hd : RestoreData H K H U F R s W) :
    RestoreData (big κ H K) (big κ K K) (big κ H K) (up κ U) (up κ F) (up κ R) s W := by
  refine ⟨up_unit hd.unit,by rw [← up_mul,hd.inv,up_one],?_,
    (up_kick _ _ _ _).trans hd.left,?_,(up_kick _ _ _ _).trans hd.right,
    (up_kick _ _ _ _).trans hd.back,(up_norm _).trans hd.norm,(up_norm _).trans hd.invnorm⟩
  · rw [big,big,combined_boltz,combined_boltz,← lift_boltz,← lift_boltz,hd.factor,
      lift_mul,lift_mul]
    change _ = (liftR κ U ⊗ₖ (1:Op ι)) * _ * (liftR κ F ⊗ₖ (1:Op ι))
    rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
  · rw [← up_adj]
    exact (up_kick _ _ _ _).trans hd.adj

variable {S₀ : Type} [Fintype S₀] [DecidableEq S₀] {d : Sites S₀}

theorem duplicate_comm {h : Interaction d} {P : Finset S₀} (hd : Divides h P) (β : ℝ) :
    Commute (weave κ (siteSwap d P)) (boltz (1/2) (big κ (β • energy h) (β • energy h))) := by
  rw [← weave_combined,weave,weave,← lay_boltz]
  change _ * _ = _ * _
  rw [← lay_mul,← lay_mul]
  exact congrArg (lay (interleave (Config d) κ)) (swap_comm hd β (1/2)).eq

theorem mid_move (hd : RestoreData H K H U F R s W)
    {X : Op ι} (hc : Commute X (boltz (1/2) K)) :
    move H (1/2) (U*X*Uᴴ) = R*X*F := by
  exact extra (show Uᴴ*U = 1 from hd.unit.1) hd.inv (by rw [ce_half,hd.factor]) hc

theorem far_bound (hd : RestoreData H K H U F R s W)
    {X : Op ι} (hc : Commute X (boltz (1/2) K)) (hx : ‖kick H s X‖ ≤ T) :
    ‖move H (↑((1:ℝ)/2+s):ℂ) (U*X*Uᴴ)‖ ≤ W*T*W := by
  rw [Complex.ofReal_add,add_comm,show (↑((1:ℝ)/2):ℂ) = 1/2 by norm_num,
    move_add,mid_move hd hc,move_real,kick_product,kick_product]
  exact three_cost hd.back hx hd.right

theorem pair_adjoint [Nonempty ι] (hh : H.IsHermitian) (hd : RestoreData H K H U F R s W)
    (hw : 0 < W) (hz : z.re = s) (ht : Tracked z H Q U M) :
    Tracked z H Q Uᴴ (W*M) :=
  track_reverse hw (unitary_bound (unitary_star hd.unit))
    ((move_cost hh hz _).le.trans hd.adj) hd.unit.2 ht

def pathPrice (W T C D : ℝ) := W*C + W * (D+T*C)

theorem moving_swap [Nonempty ι] [Nonempty κ]
    (hh : H.IsHermitian) (hk : K.IsHermitian) (hd : RestoreData H K H U F R s W)
    (hw : 0 < W) (ht : 0 < T) (hz : z.re = s) (hu : Tracked z H Q U M)
    (hS : S ∈ unitary _) (hT : ‖kick (big κ H K) s S‖ ≤ T)
    (he : Tested z (err (big κ H K) z (Q ⊗ₖ powM (gibbs 1 K) z) S) N) :
    Tested z (err (big κ H K) z (Q ⊗ₖ powM (gibbs 1 K) z)
      (up κ U * S * (up κ U)ᴴ)) (pathPrice W T M N) := by
  have ha := pair_track hk (unitary_bound (one_mem _)) hu
  have hb := pair_track hk (unitary_bound (one_mem _)) (pair_adjoint hh hd hw hz hu)
  change Tested z (err _ _ _ (up κ U)) M at ha
  change Tested z (err _ _ _ (up κ Uᴴ)) (W*M) at hb
  rw [up_adj] at hb
  have hm (A : Op ((ι × κ) × ι)) := move_cost (big_herm hh hk) hz A
  have h1 := err_unit_step ht (up_unit hd.unit) ((hm S).le.trans hT) ha he
  exact err_unit_step hw (Submonoid.mul_mem _ (up_unit hd.unit) hS)
    ((hm _).le.trans (duplicate_restore hd).adj) h1 hb

end TwoD.D
