import LaneD.TrackStage
import LaneB.Prune
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {I : Finset (Fin h.count)}

def varied (h : Interaction d) (w : Fin h.count → ℝ) : Interaction d where
  count := h.count
  supp := h.supp
  term := fun i => w i • h.term i
  herm := fun i => (h.herm i).smul (show IsSelfAdjoint (w i) by simp [IsSelfAdjoint])
  localTerm := fun i => supported_scale (h.localTerm i) _

theorem varied_bound (hb : Bounded b β h) {w : Fin h.count → ℝ}
    (hw : ∀ i, |w i| ≤ 1) : Bounded b β (varied h w) := by
  refine ⟨hb.1,fun i => ⟨(hb.2 i).1,?_⟩⟩
  change ‖β • (w i • h.term i)‖ ≤ _
  rw [smul_comm,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hb.2 i).2

def packet (β : ℝ) (h : Interaction d) (w : Fin h.count → ℝ) :=
  ∑ i, w i • (β • h.term i)

theorem packet_eq (β : ℝ) (h : Interaction d) (w : Fin h.count → ℝ) :
    packet β h w = β • energy (varied h w) := by
  simp only [packet,energy,varied,Finset.smul_sum,smul_comm β]
  rfl

theorem packet_one (β : ℝ) (h : Interaction d) :
    packet β h (fun _ => 1) = β • energy h := by
  simp only [packet,one_smul,energy,Finset.smul_sum]

theorem packet_sub (β : ℝ) (h : Interaction d) (w v : Fin h.count → ℝ) :
    packet β h w - packet β h v = packet β h (fun i => w i-v i) := by
  simp only [packet,sub_smul,Finset.sum_sub_distrib]

def mixAt (a c : Bool) (t : ℝ) := factorAt a+t*(factorAt c-factorAt a)

theorem mix_mem (a c : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    mixAt a c t ∈ Icc (0:ℝ) 1 := by
  cases a <;> cases c <;> simp only [mixAt,factorAt,ite_true,Bool.false_eq_true,ite_false,
    mem_Icc] <;> constructor <;> linarith [ht.1,ht.2]

def cutBase (β : ℝ) (h : Interaction d) (a : Fin h.count → Bool) := β • energy (prune h a)

def restored (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) :=
  cutBase β h c - cutBase β h a

theorem cut_packet (β : ℝ) (h : Interaction d) (a : Fin h.count → Bool) :
    cutBase β h a = packet β h (fun i => factorAt (a i)) := (packet_eq _ _ _).symm

theorem mix_packet (β : ℝ) (h : Interaction d) (a c : Fin h.count → Bool) (t : ℝ) :
    cutBase β h a + t • restored β h a c =
      packet β h (fun i => mixAt (a i) (c i) t) := by
  simp only [restored,cut_packet,packet,mixAt,add_smul,sub_smul,mul_smul,smul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum]

def Few (h : Interaction d) (I : Finset (Fin h.count)) (w : Fin h.count → ℝ) :=
  (∀ i, |w i| ≤ 1) ∧ ∀ i, i ∉ I → w i = 0

def CutSet (h : Interaction d) (I : Finset (Fin h.count)) (a c : Fin h.count → Bool) :=
  ∀ i, i ∉ I → a i = true ∧ c i = true

variable {a c : Fin h.count → Bool} {t : ℝ}

theorem cut_few (hc : CutSet h I a c) :
    Few h I (fun i => factorAt (c i) - factorAt (a i)) :=
  ⟨fun i => factor_dist _ _,fun i hi => by dsimp only; rw [(hc i hi).1,(hc i hi).2,sub_self]⟩

theorem mix_few (hc : CutSet h I a c) (ht : t ∈ Icc (0:ℝ) 1) :
    Few h I (fun i => mixAt (a i) (c i) t - 1) := by
  refine ⟨fun i => abs_le.mpr ?_,fun i hi => ?_⟩
  · have hm := mix_mem (a i) (c i) ht
    constructor <;> linarith [hm.1,hm.2]
  · simp [(hc i hi).1,(hc i hi).2,mixAt,factorAt]

theorem reverse_few {w v : Fin h.count → ℝ} (hf : Few h I (fun i => w i-v i)) :
    Few h I (fun i => v i-w i) :=
  ⟨fun i => by rw [abs_sub_comm];exact hf.1 i,fun i hi => by dsimp only; rw [← neg_sub,show w i-v i = 0 from hf.2 i hi,neg_zero]⟩

theorem packet_few {w : Fin h.count → ℝ} (hf : Few h I w) :
    packet β h w = ∑ i ∈ I, w i • (β • h.term i) :=
  (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
    by rw [hf.2 i hi,zero_smul])).symm

end TwoD.D
