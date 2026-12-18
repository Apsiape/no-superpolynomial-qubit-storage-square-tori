import LaneD.Growth
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open Real TwoD.A TwoD.B

variable {R s : ℝ}

theorem pairWall_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    Grows (fun x : Sizes R => pairWall b s x.m) :=
  (wall_grows b hR hs).mul (wall_grows b hR hs)

theorem gatePrice_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    Grows (fun x : Sizes R => gatePrice b s x.m) := by
  have hw := wall_grows b hR hs
  have hM := mass_grows b hR
  have h1 := Grows.const R zero_le_one
  have h2 := Grows.const R (show (0:ℝ) ≤ 2 by norm_num)
  have hv := (h2.mul hM).add h1
  have he := (hv.mul hw).add (hw.mul (h1.add (hv.mul hw.sq)))
  have hf := hw.mul (he.mul (Grows.const R (kernelCost_nn 0 (2*π+1))))
  exact hf.mul ((Grows.m hR).mul (Grows.const R (termCost_nn b)))

theorem pairPrice_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    Grows (fun x : Sizes R => pairPrice b s x.m) :=
  ((Grows.const R zero_le_one).add (wall_grows b hR hs)).mul (gatePrice_grows b hR hs)

theorem frontPrice_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) (k : ℕ) :
    Grows (fun x : Sizes R => frontPrice b s x.m k x.n) := by
  have hj := zero_le_one.trans b.hJ
  have h1 := Grows.scaled (f := fun x => (x.m:ℝ)) hR
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hj) hs) Sizes.hm
  have h2 := Grows.scaled (f := fun x => (x.n:ℝ)) hR
    (mul_nonneg (perimeterRate_nn b k) hs) Sizes.hn
  convert (h1.mul h2).mul h1 using 1
  funext x
  simp only [frontPrice,cutMass,← Real.exp_add]
  ring_nf

theorem fee_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) (k : ℕ) :
    Grows (fun x : Sizes R => fee b s x.m k x.n x.l) := by
  have ht := frontPrice_grows b hR hs k
  have hw := pairWall_grows b hR hs
  have ha := pairPrice_grows b hR hs
  have hd := (Grows.l R).mul (ht.mul (Grows.const R (show 0 ≤ (b.d₀:ℝ)^4 by positivity)))
  exact (hw.mul ha).add (hw.mul (hd.add (ht.mul ha)))

def expense (b : Bounds) (s : ℝ) (k : ℕ) (x : Sizes R) :=
  2 * (pairWall b s x.m)^2 *
    ((fee b s x.m k x.n x.l * exp x.h * exp (1+(decay*s)^2)) ^ (2*s) *
    (exp 1 * (1+pairWall b s x.m*frontPrice b s x.m k x.n*pairWall b s x.m)) ^ (1-2*s))

theorem Grows.power {f : Sizes R → ℝ} (hf : Grows f) {p : ℝ} (hp : 0 ≤ p) :
    Grows (fun x => f x ^ p) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a*p,mul_nonneg ha hp,fun x => ⟨Real.rpow_nonneg (h x).1 _,?_⟩⟩
  rw [mul_right_comm,Real.exp_mul]
  exact Real.rpow_le_rpow (h x).1 (h x).2 hp

theorem expense_grows (b : Bounds) (hR : 0 ≤ R) (hs : 0 ≤ s) (hq : s ≤ 1/4) (k : ℕ) :
    Grows (expense (R := R) b s k) := by
  have hw := pairWall_grows b hR hs
  have ht := frontPrice_grows b hR hs k
  have h1 := Grows.const R zero_le_one
  have hx : Grows (fun x : Sizes R => exp x.h) :=
    ⟨1,zero_le_one,fun x => ⟨(exp_pos _).le,by rw [one_mul]⟩⟩
  have ha := ((fee_grows b hR hs k).mul hx).mul
    (Grows.const R (exp_pos (1+(decay*s)^2)).le)
  have hb := (Grows.const R (exp_pos 1).le).mul (h1.add ((hw.mul ht).mul hw))
  exact ((Grows.const R (by norm_num : (0:ℝ) ≤ 2)).mul hw.sq).mul
    ((ha.power (by linarith : 0 ≤ 2*s)).mul (hb.power (by linarith : 0 ≤ 1-2*s)))

end TwoD.D
