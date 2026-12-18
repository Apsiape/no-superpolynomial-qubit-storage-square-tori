import LaneB.CoastRows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
structure CoastLine (s : Finset (Torus L)) (m w k : ℕ) where
  level : ℕ
  count : (innerStrip s level w).card ≤ (coastSide m)^2*w*k
  area : (rim s level k).card ≤ coastArea m k

def CoastLine.inside (p : CoastLine s m n k) := ballOn s p.level
def CoastLine.belt (p : CoastLine s m n k) := rim s p.level (2*k)
def CoastLine.band (p : CoastLine s m n k) := rim s p.level k

structure Coast (s : Finset (Torus L)) (m w h k : ℕ) where
  right : CoastLine s m w k
  second : CoastLine s m w k
  first : CoastLine s m w k
  left : CoastLine s m w k
  ne : s.Nonempty
  low : h + 2*k < right.level
  mid₁ : right.level + 4*k < second.level
  mid₂ : second.level + 4*k < first.level
  mid₃ : first.level + 4*k < left.level
  high : left.level + 2*k ≤ 5*h

theorem coasts_exist (hi : Island h m s) (hs : s.Nonempty) (hh : h ≤ 11*k)
    (hk : 0 < k) (hl : 10*k ≤ h) (w : ℕ) :
    Nonempty (Coast s m w h k) := by
  have build (b : ℕ) (hb : b ≤ 39*k) :
      ∃ q : CoastLine s m w k, b ≤ q.level ∧ q.level < b+k := by
    obtain ⟨p,h₁,h₂,h₃⟩ := coast_level hi hs hh hk w b (by omega)
    have ht : rim s p k ⊆ ballOn s (5*h) := by
      intro x hx
      rw [in_rim] at hx
      rw [ball_iff hs]
      unfold offset at hx
      omega
    exact ⟨⟨p,h₃,(Finset.card_le_card ht).trans (coast_area hi hh hk)⟩,h₁,h₂⟩
  obtain ⟨a,ha,h₁⟩ := build (15*k) (by omega)
  obtain ⟨b,hb,h₂⟩ := build (23*k) (by omega)
  obtain ⟨c,hc,h₃⟩ := build (31*k) (by omega)
  obtain ⟨d,hd,h₄⟩ := build (39*k) (by omega)
  exact ⟨⟨a,b,c,d,hs,by omega,by omega,by omega,by omega,by omega⟩⟩

variable (p : Coast s m n h k)

def Coast.middle := p.right.insideᶜ ∩ p.left.inside
def Coast.front := p.left.belt ∪ p.left.insideᶜ
def Coast.back := p.right.belt ∪ p.right.inside

theorem Coast.contained : p.right.inside ⊆ p.left.inside :=
  ball_mono _ (by have := p.mid₁; have := p.mid₂; have := p.mid₃; omega)

structure CoastGaps : Prop where
  back_second : p.back ⊆ p.second.inside
  nested : p.second.inside ⊆ p.first.inside
  front_first : p.front ⊆ p.first.insideᶜ
  far_second : p.first.belt ⊆ p.second.insideᶜ
  far_front : p.first.belt ⊆ p.frontᶜ
  far_back : p.second.belt ⊆ p.backᶜ
  first_mid : p.first.belt ⊆ p.middle
  second_mid : p.second.belt ⊆ p.middle
  mid_outer : p.middle ⊆ ballOn s (5*h)
  inside_out : p.right.insideᶜ ⊆ (ballOn s h)ᶜ
  rotation : p.left.belt ∪ p.right.belt ⊆ ballOn s (5*h) ∩ (ballOn s h)ᶜ
  back_outer : p.back ⊆ ballOn s (5*h)
  clear : Disjoint p.front p.back

set_option maxHeartbeats 900000 in
theorem Coast.gaps : CoastGaps p := by
  have ha := p.low
  have hb := p.mid₁
  have hc := p.mid₂
  have hd := p.mid₃
  have he := p.high
  constructor <;> simp only [Finset.disjoint_left,Finset.subset_iff,Coast.middle,Coast.front,Coast.back,
    CoastLine.inside,CoastLine.belt,Finset.mem_inter,Finset.mem_union,Finset.mem_compl,
    in_rim,ball_iff p.ne,offset]
  all_goals intros; omega

end TwoD.B

