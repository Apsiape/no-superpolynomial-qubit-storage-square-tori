import LaneB.Annulus
import LaneB.FinalAverage
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {d₀ z m : ℕ} {r J β C c : ℝ} {H : Interaction e}

def neighborhoods (h : ℕ) (l : List (Finset (Torus L))) := l.map (fun s => ballOn s h)

def annuli (h m : ℕ) (W : Alg e) (B C c : ℝ) :=
  ∀ s : Finset (Torus L), s.Nonempty → Island h m s →
    ∃ i j : ℕ, Nonempty (Annulus (ι := Fin i) (κ := Fin j) s W h B C c)

theorem island_account {N A : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ A) (hc : 0 ≤ C) (h : ℕ) (c : ℝ) :
    N * (islandGrad C N h * A + islandScale C c N h + islandScale C c N h) +
      N * (2 * islandScale C c N h) = islandErr C c N h A := by
  unfold islandGrad islandScale islandErr
  ring

set_option maxHeartbeats 850000 in
theorem islands (hβ : 0 < β) (hh : Sheet d₀ r J z H) (h0 : 0 < h)
    (hc : 0 ≤ C) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : rotatingTests f.basis h δ)
    (ht : d₀^2*(2*δ) ≤ 2*islandScale C c (volume L) h)
    (hp : annuli h m (G β (energy H)) (sweepConst d₀ r J z β) C c) :
    TwoD.J.Islands h m (G β (energy H)) f (theta d₀ r J z β) C c := by
  let W := G β (energy H)
  intro F X hx s hs
  obtain ⟨I,hi,hgap,rfl⟩ := hs
  let K := I.filter Finset.Nonempty
  have hk : K ⊆ I := Finset.filter_subset _ _
  have hne (s) (h : s ∈ K) := (Finset.mem_filter.mp h).2
  have hn := spacing_card h0 (I := K) (fun s h t h' => hgap s (hk h) t (hk h')) hne
  let A := (grad F W X)^(theta d₀ r J z β)
  let N := volume L
  let E := islandScale C c N h
  let R := islandGrad C N h * A+E
  let l := neighborhoods h K.toList
  have step : ∀ s ∈ l, IslandStep W X l s R E := by
    intro t ht'
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp ht'
    have hK := Finset.mem_toList.mp hu'
    obtain ⟨i,j,⟨q⟩⟩ := hp u (hne u hK) (hi u (hk hK))
    exact annulus_step hβ hh h0 q F hx K.toList (fun t ht'' he =>
      hgap u (hk hK) t (hk (Finset.mem_toList.mp ht'')) he.symm)
  obtain ⟨Y,hy,hY,hcost⟩ := islands_list W X hx l step
  let S₀ := I.biUnion id
  have hy' (x) (hx : x ∈ S₀) : Supported e (ballOn {x} h)ᶜ Y := by
    obtain ⟨u,hi',hx'⟩ := Finset.mem_biUnion.mp hx
    have hk' : u ∈ K := Finset.mem_filter.mpr ⟨hi',⟨x,hx'⟩⟩
    have hsub : ballOn {x} h ⊆ ballOn u h := by
      intro z hz
      obtain ⟨y,hy,hyz⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,by rwa [Finset.mem_singleton.mp hy],hyz⟩
    exact supported_mono (compl_le_compl hsub)
      (hY _ (List.mem_map.mpr ⟨u,Finset.mem_toList.mpr hk',rfl⟩))
  let Y' := rotate f.basis Y
  refine ⟨averageOut S₀ Y',avg_hc _ (rotate_HC _ hy),avg_support _ _,?_⟩
  have hw : TwoD.hs (rotate f.basis W) = 1 := (rotate_hs _ _).trans (gibbs_hs H β)
  have hN : 0 ≤ N := by unfold N TwoD.J.volume; positivity
  have ha : 0 ≤ A := Real.rpow_nonneg (grad_nonneg _ _ _) _
  have he : 0 ≤ E := by unfold E islandScale; positivity
  have hr : 0 ≤ R := by unfold R islandGrad; positivity
  have h₁ : rightNorm (rotate f.basis W) (Y'-averageOut S₀ Y') ≤ N*(2*E) :=
    (op_right hw).trans ((final_avg hu hy hy' (fun x => (hh.1 x).1) hδ).trans
      (mul_le_mul_of_nonneg_left ht hN))
  have h₂ : rightNorm (rotate f.basis W) (rotate f.basis X-Y') ≤ N*(R+E) := by
    rw [show Y' = rotate f.basis Y from rfl,← map_sub,right_rotate]
    have hl : (l.length : ℝ) ≤ N := by
      unfold l neighborhoods
      rw [List.length_map,Finset.length_toList]
      exact Nat.cast_le.mpr hn
    exact hcost.trans (mul_le_mul_of_nonneg_right hl (add_nonneg hr he))
  rw [right_reverse]
  exact (right_triangle _ _ Y' _).trans
    ((add_le_add h₂ h₁).trans_eq (island_account hN ha hc h c))


end TwoD.B
