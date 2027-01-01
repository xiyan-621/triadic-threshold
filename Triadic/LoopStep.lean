import Triadic.LoopMean

/-! # Replacing one of the four centred factors -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

variable {z w r : ℝ}

theorem loop_next (h : l.Regular J) (p : LoopAt A u v a b)
    (hj : l.Timed J ε (fun i => j i+1)) (hl : l.SignedAt J ε L)
    (hm : l.SignedAt J ε M) (hn : l.SignedAt J ε N)
    (h₁ : l.Near ε (triangleMean A v a b ρ (s.edges j) N M) z)
    (h₂ : l.Near ε (triangleMean A u b a ρ (s.edges j) L M) w)
    (h₀ : l.Near ε (loopMean A u v a b ρ (s.innov (fun i => j i+1)) L M N) r) :
    l.Near ε (loopMean A u v a b ρ (s.centered (fun i => j i+1)) L M N)
      (r + (z+w)/2) := by
  have hp := hj.prev h
  have hy := loop_reuse h p hp hl hm hn h₁ h₂
  have he : l.Mixed J (without (loopGraph u v a b) u v) (chainInk u v a b L M N) := by
    rw [p.erase];exact loop_mixed p hl hm hn
  have h₃ := h.border_scaled p.repl p.geometry.2.1 p.geometry.2.2.1.ge he hj.le ρ
  rw [p.erase] at h₃
  apply ((h₀.add (hp.lin.mul hy)).change (b := r + (z+w)/2) (by
    linarith only [congrArg (fun x => x*z) beta_root,congrArg (fun x => x*w) beta_root])).move
  apply h₃.of_eq
  filter_upwards with i
  rw [p.as_path,p.as_path,Tower.back,if_pos LoopAt.held,zero_mul,sub_zero]
  rfl

theorem loop_step (h : l.Regular J) (p : LoopAt A u v a b)
    (hj : l.Timed J ε j) (hl : l.SignedAt J ε L) (hm : l.SignedAt J ε M)
    (hn : l.SignedAt J ε N)
    (h₁ : ∀ k, l.Timed J ε k → l.Near ε (triangleMean A v a b ρ (s.edges k) N M) z)
    (h₂ : ∀ k, l.Timed J ε k → l.Near ε (triangleMean A u b a ρ (s.edges k) L M) w)
    (h₀ : l.Near ε (loopMean A u v a b ρ (s.innov j) L M N) r) :
    l.Near ε (loopMean A u v a b ρ (s.centered j) L M N) (r + (z+w)/2) := by
  rcases l.cases (fun i => j i = 0) with he|he
  · apply (hj.start he _).of_eq
    filter_upwards [he] with i hi
    simp [loopMean,Tower.centered,hi,s.X_zero,Names.mass]
  let k := fun i => j i-1
  have hk : ∀ᶠ i in l.L, k i+1 = j i := he.mono fun _ hi => Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
  have ht : l.Timed J ε (fun i => k i+1) := hj.eq hk
  have hz : l.Near ε (loopMean A u v a b ρ (s.innov (fun i => k i+1)) L M N) r := by
    apply h₀.of_eq
    exact hk.mono fun _ hi => by simp only [loopMean,Tower.innov,hi]
  apply (loop_next h p ht hl hm hn (h₁ k (ht.prev h)) (h₂ k (ht.prev h)) hz).of_eq
  exact hk.mono fun _ hi => by simp only [loopMean,Tower.centered,hi]

theorem loop_noise (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (loopMean A u v a b ρ (s.innov j) (s.innov j) (s.innov j) (s.innov j)) 0 := by
  have hh := h.read.all_noise p.repl.dom p.geometry.1.can (m := solid (s.innov j))
    (fun _ _ => ⟨j,hj.le,Eventually.of_forall fun _ => rfl⟩) ρ
  rw [p.geometry.2.2.1] at hh
  apply (hj.near.prec.tiny (times_t_sq hh) (by decide)).of_eq
  filter_upwards with i
  rw [loopMean,value,density]
  congr 1
  apply mass_congr
  intro x _
  rw [word_erase p.repl.mem,show (loopGraph u v a b).erase {u,v} = _ from p.erase,p.path_word]
  dsimp only [solid]
  ring

end Cut
end Triadic.Fine
