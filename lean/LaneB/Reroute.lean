import LaneB.Install
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem toggle_route {s u : Finset (Torus L)} (hd : Disjoint s u) (b : Bool) (x : Torus L) :
    toggle b s (route b u x) = route b (u ∪ s) x := by
  by_cases hx : x ∈ s
  · have h : x ∉ u := Finset.disjoint_left.mp hd hx
    cases b <;> simp [toggle,route,h,hx]
  · simp [toggle,route,hx]

theorem toggle_other {s u : Finset (Torus L)} (hd : Disjoint s u) (b : Bool) (x : Torus L) :
    toggle b s (otherRoute b u x) = otherRoute b (u ∪ s) x := by
  by_cases hx : x ∈ s
  · have h : x ∉ u := Finset.disjoint_left.mp hd hx
    cases b <;> simp [toggle,route,otherRoute,h,hx]
  · simp [toggle,route,otherRoute,hx]

theorem reroute_drawn {s u : Finset (Torus L)} (hd : Disjoint s u) (b : Bool) (T : Alg e) :
    reroute b s (drawn e b u T) = drawn e b (u ∪ s) T := by
  ext i j
  have he (p : Config (doubled e)) (x : Torus L) :
      (toggleCfg e b s p (route b u x) : Local e x) = p (route b (u ∪ s) x) :=
    eq_of_heq (value_heq p (toggle_route hd b x))
  have hf (p : Config (doubled e)) (x : Torus L) :
      (toggleCfg e b s p (otherRoute b u x) : Local e x) = p (otherRoute b (u ∪ s) x) :=
    eq_of_heq (value_heq p (toggle_other hd b x))
  have hh (v : Finset (Torus L)) (p q : Config (doubled e)) :
      drawn e b v T p q = if ∀ x, p (otherRoute b v x) = q (otherRoute b v x)
        then T (fun x => p (route b v x)) (fun x => q (route b v x)) else 0 := rfl
  rw [reroute,submatrix_apply,hh,hh]
  have hn (p : Config (doubled e)) :
      (fun x => toggleCfg e b s p (route b u x) : Config e) =
        (fun x => p (route b (u ∪ s) x)) := funext (he p)
  have hg : (∀ x, toggleCfg e b s i (otherRoute b u x) = toggleCfg e b s j (otherRoute b u x)) ↔
      ∀ x, i (otherRoute b (u ∪ s) x) = j (otherRoute b (u ∪ s) x) :=
    forall_congr' fun x => (congrArg₂ Eq (hf i x) (hf j x)).to_iff
  split_ifs <;> first | exact congrArg₂ (fun p q : Config e => T p q) (hn i) (hn j) | rfl | tauto

theorem reroute_fixed {T : Alg (doubled e)} (b : Bool) {s : Finset (Torus L)}
    (ht : Supported (doubled e) (layers s)ᶜ T) : reroute b s T = T := by
  obtain ⟨A,rfl⟩ := ht
  ext i j
  have he (p : Config (doubled e)) :
      restrictCfg (layers s)ᶜ (toggleCfg e b s p) = restrictCfg (layers s)ᶜ p := by
    funext q
    have h : q.val.2 ∉ s := by simpa [layers] using q.property
    exact eq_of_heq (value_heq p (show toggle b s q.val = q.val by simp [toggle,h]))
  have h1 (p : Slots L) : toggle b s p ∈ layers s ↔ p ∈ layers s := by simp [toggle,layers]
  have h2 : (∀ p ∉ (layers s)ᶜ, toggleCfg e b s i p = toggleCfg e b s j p) ↔
      ∀ p ∉ (layers s)ᶜ, i p = j p := by
    constructor
    · intro h p hp
      have h' : toggle b s p ∉ (layers s)ᶜ := by simpa [h1] using hp
      have g (a : Config (doubled e)) : (toggleCfg e b s a (toggle b s p) : Local e p.2) = a p := by
        exact eq_of_heq (value_heq a (toggle_sq b s p))
      exact (g i).symm.trans ((h (toggle b s p) h').trans (g j))
    · intro h p hp
      exact h _ (show toggle b s p ∉ (layers s)ᶜ by simpa [h1] using hp)
  rw [reroute,submatrix_apply,embed_out,embed_out,he,he]
  split_ifs <;> first | rfl | tauto


end TwoD.B
