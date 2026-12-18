import LaneD.PatchEstimate
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open Real TwoD.A TwoD.B

structure Sizes (R : ℝ) where
  h : ℝ
  m : ℕ
  n : ℕ
  l : ℕ
  hh : 1 ≤ h
  hm : (m:ℝ) ≤ R*h
  hn : (n:ℝ) ≤ R*h
  hl : (l:ℝ) ≤ exp h

variable {R : ℝ} {f g : Sizes R → ℝ}

theorem Sizes.nn (x : Sizes R) : 0 ≤ x.h := zero_le_one.trans x.hh

def Grows (f : Sizes R → ℝ) :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ x, 0 ≤ f x ∧ f x ≤ exp (a*x.h)

theorem Grows.const (R : ℝ) {c : ℝ} (hc : 0 ≤ c) : Grows (fun _ : Sizes R => c) :=
  ⟨c,hc,fun x => ⟨hc,(le_mul_of_one_le_right hc x.hh).trans
    (by linarith [Real.add_one_le_exp (c*x.h)])⟩⟩

theorem Grows.mul (hf : Grows f) (hg : Grows g) : Grows (fun x => f x * g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,add_nonneg ha hb,fun x => ⟨mul_nonneg (hf x).1 (hg x).1,?_⟩⟩
  rw [add_mul,Real.exp_add]
  exact mul_le_mul (hf x).2 (hg x).2 (hg x).1 (exp_pos _).le

theorem Grows.add (hf : Grows f) (hg : Grows g) : Grows (fun x => f x + g x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b+1,by positivity,fun x => ⟨add_nonneg (hf x).1 (hg x).1,?_⟩⟩
  have hl : f x ≤ exp ((a+b)*x.h) := (hf x).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) x.nn))
  have hr : g x ≤ exp ((a+b)*x.h) := (hg x).2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) x.nn))
  rw [add_mul,one_mul,Real.exp_add]
  exact (add_le_add hl hr).trans (by rw [← mul_two];exact mul_le_mul_of_nonneg_left
                                             (by linarith [x.hh,Real.add_one_le_exp x.h]) (exp_pos _).le)

theorem Grows.sq (hf : Grows f) : Grows (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Grows.linear (hR : 0 ≤ R) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ R*x.h) :
    Grows f :=
  ⟨R,hR,fun x => ⟨hf x,(hg x).trans (by linarith [Real.add_one_le_exp (R*x.h)])⟩⟩

theorem Grows.m (hR : 0 ≤ R) : Grows (fun x : Sizes R => (x.m:ℝ)) :=
  Grows.linear hR (fun _ => by positivity) Sizes.hm

theorem Grows.l (R : ℝ) : Grows (fun x : Sizes R => (x.l:ℝ)) :=
  ⟨1,zero_le_one,fun x => ⟨by positivity,by simpa using x.hl⟩⟩

theorem Grows.scaled (hR : 0 ≤ R) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ R*x.h) :
    Grows (fun x => exp (f x*c)) := by
  refine ⟨R*c,mul_nonneg hR hc,fun x => ⟨(exp_pos _).le,Real.exp_le_exp.mpr ?_⟩⟩
  rw [mul_right_comm R]
  exact mul_le_mul_of_nonneg_right (h _) hc

theorem mass_grows (b : Bounds) (hR : 0 ≤ R) :
    Grows (fun x : Sizes R => cutMass b x.m) :=
  (Grows.m hR).mul (Grows.const _ (mul_nonneg (by norm_num) (zero_le_one.trans b.hJ)))

theorem wall_grows (b : Bounds) (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    Grows (fun x : Sizes R => wall s (cutMass b x.m)) := by
  have hj := zero_le_one.trans b.hJ
  have h1 := Grows.scaled (f := fun x => (x.m:ℝ)) hR
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hj) hs) Sizes.hm
  have h2 := Grows.scaled (f := fun x => (x.m:ℝ)) hR
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hj) kernelPair_nn) Sizes.hm
  convert (h1.mul (h1.mul h2)).mul h1 using 1
  funext x
  simp only [wall,cutMass,← Real.exp_add]
  ring_nf

end TwoD.D
