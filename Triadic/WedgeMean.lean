import Triadic.WedgeCollision

/-! # The two-edge path with both factors and with only one factor centred -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def wedgeMean {s : Tower} (A : SetOf) (u v a : ℕ) (ρ : Pins s) (K M : Kernel s) (i : ℕ) :=
  s.t i^2 * Names.mass A ∅ (ρ i) (fun x => M i (edge x {u,a}) * K i (edge x {u,v}))

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem Readable.all_noise (hs : l.Readable J) (hb : pts B ⊆ A) (hc : Can ∅ B)
    (hm : ∀ e ∈ B, l.ObservedZ J m e) (ρ : Pins s) :
    l.O (-2*credit ∅ B) (value A ∅ B ρ m) := by
  obtain ⟨τ,hτ,he⟩ := noise_clock hm
  obtain ⟨w,hw⟩ := hc
  apply ((signed hs hb (empty_subset _) hw.orient hτ ρ).up
    (by unfold credit grade;omega : grade (pts B \ ∅) B B ≤ -2*credit ∅ B)).of_eq
  exact he.mono fun _ hi => by unfold value density;rw [hi]

theorem wedge_noise (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (ρ : Pins s) :
    l.Near ε (wedgeMean A u v a ρ (s.innov j) (s.innov k)) 0 := by
  let n := writeOn (solid (s.innov k)) {{u,v}} (s.innov j)
  have hh : ∀ e ∈ fork u v a, l.ObservedZ J n e := by
    intro e _
    by_cases he : e ∈ ({{u,v}} : Edges)
    · exact ⟨j,hj.le,Eventually.of_forall fun _ => if_pos he⟩
    exact ⟨k,hk.le,Eventually.of_forall fun _ => if_neg he⟩
  have hs := h.read.all_noise p.repl.dom p.geometry.1.can hh ρ
  rw [p.geometry.2.2] at hs
  apply (hj.near.prec.tiny (times_t_sq hs) (by decide)).of_eq
  filter_upwards with i
  rw [wedgeMean,value,density]
  congr 1
  apply mass_congr
  intro x _
  have he : ({u,v} : Edge ℕ) ∉ ({{u,a}} : Edges) := by simpa using p.different
  unfold n
  rw [fork,write_one he,word,prod_singleton]
  rfl

theorem wedge_equation (h : l.Regular J) (p : ForkAt A u v a)
    (hj : l.Timed J ε (fun i => j i+1)) (hm : l.SignedAt J ε M) (ρ : Pins s)
    {z : ℝ} (hz : l.Near ε (wedgeMean A u v a ρ (s.innov (fun i => j i+1)) M) z) :
    l.Near ε (fun i => wedgeMean A u v a ρ (s.centered (fun i => j i+1)) M i -
      s.a A i (j i)*wedgeMean A u v a ρ (s.centered j) M i) (z+two.root/2) := by
  have hp := hj.prev h
  have hw := wedge_reuse h p hm hp ρ
  have h₁ := hz.add (hp.lin.mul hw)
  have h₂ : l.Mixed J (without (fork u v a) u v) (solid M) := by
    rw [p.erase];exact hm.arm p
  have h₃ := h.border_scaled p.repl p.geometry.2.1 p.geometry.2.2.ge h₂ hj.le ρ
  have hn : ¬Held ∅ {{u,a}} v := by
    rw [Held,show pts ({{u,a}} : Edges) = {u,a} by ext;simp]
    simp [p.uv.symm,p.va]
  apply (h₁.change (b := z+two.root/2) (by
    linarith only [congrArg (fun q => q*two.root) beta_root])).move
  rw [p.erase] at h₃
  simpa only [wedgeMean,Tower.back,if_neg hn,words,word,prod_singleton,solid,Tower.innov,
    Tower.centered] using h₃

end Cut
end Triadic.Fine
