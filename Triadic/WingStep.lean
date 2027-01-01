import Triadic.LastPage

/-! # Removing one innovation or centred leg -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

variable {r z : ℝ}

def SpineValue (l : Cut s) (J : ℕ → ℕ) (ε : ℕ → ℝ) (A : SetOf) (B : Edges)
    (u v : ℕ) (ρ : Pins s) (m : Ink s) (z : ℝ) :=
  l.Dated J ε (fun i => m i {u,v}) ∧
    ∀ k, l.Timed J ε k → l.Near ε (value A ∅ B ρ (writeOn m {{u,v}} (s.edges k))) z

theorem SpineValue.flip (h : l.SpineValue J ε A B u v ρ m z) :
    l.SpineValue J ε A B v u ρ m z := by
  rw [SpineValue,pair_comm v u]
  exact h

theorem page_change (h : l.Regular J) (p : LastPage A B u v a)
    (hm : l.Raw J B m) (hz : l.SpineValue J ε A B u v ρ m z)
    (hj : l.Timed J ε j) (hM : l.Dated J ε M) :
    l.Near ε (fun i => pageMean A B u v a ρ m (s.centered j) M i -
      pageMean A B u v a ρ m (s.innov j) M i) (z/2) := by
  let n := writeOn m {{a,v}} M
  have hn := hm.mark hM ({a,v} : Edge ℕ)
  have hne : ({u,v} : Edge ℕ) ∉ ({{a,v}} : Edges) := by
    simpa only [mem_singleton] using ne_of_mem_of_not_mem p.spine p.clear
  have h₁ : l.Dated J ε (fun i => n i {u,v}) := by simpa only [n,writeOn,if_neg hne] using hz.1
  have h₂ : l.Dated J ε (fun i => n i {a,v}) := by simpa [n,writeOn] using hM
  have h₃ : ∀ k, l.Timed J ε k → l.Near ε
      (value A ∅ ((insert ({a,v} : Edge ℕ) B).erase {a,v}) ρ (writeOn n {{u,v}} (s.edges k))) z := by
    rw [erase_insert p.clear]
    intro k hk
    apply (hz.2 k hk).of_eq
    filter_upwards with i
    rw [value,density,word_eq (m := writeOn n {{u,v}} (s.edges k) i)
      (n := writeOn m {{u,v}} (s.edges k) i) (B := B) (by
        intro e he
        have h' : e ∉ ({{a,v}} : Edges) := by simpa using ne_of_mem_of_not_mem he p.clear
        simp only [n,writeOn,if_neg h'])]
    rfl
  apply (wing_change h p.wing hj hn h₁ h₂ h₃).of_eq
  filter_upwards with i
  rw [pageMean,pageMean,avgPins,avgPins,← mass_sub]
  refine mass_congr fun x _ => ?_
  dsimp only [words,Tower.centered,Tower.innov]
  rw [write_one p.clear,pair_comm a v]
  ring

theorem page_X (h : l.Regular J) (p : LastPage A B u v a)
    (hm : l.Raw J B m) (hz : l.SpineValue J ε A B u v ρ m z)
    (hj : l.Timed J ε j) (hM : l.Dated J ε M)
    (h₀ : l.Near ε (pageMean A B u v a ρ m (s.innov j) M) r) :
    l.Near ε (pageMean A B u v a ρ m (s.centered j) M) (r+z/2) :=
  (h₀.add (page_change h p hm hz hj hM)).of_eq (Eventually.of_forall fun _ => by ring)

theorem page_Y (h : l.Regular J) (p : LastPage A B u v a)
    (hm : l.Raw J B m) (hz : l.SpineValue J ε A B u v ρ m z)
    (hj : l.Timed J ε j) (hM : l.Dated J ε M)
    (h₀ : l.Near ε (pageMean A B u v a ρ m M (s.innov j)) r) :
    l.Near ε (pageMean A B u v a ρ m M (s.centered j)) (r+z/2) := by
  rw [pageMean_flip] at h₀ ⊢
  exact page_X h p.flip hm hz.flip hj hM h₀

theorem page_XX (h : l.Regular J) (p : LastPage A B u v a)
    (hm : l.Raw J B m) (hz : l.SpineValue J ε A B u v ρ m z)
    (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (h₀ : l.Near ε (pageMean A B u v a ρ m (s.innov j) (s.innov k)) r) :
    l.Near ε (pageMean A B u v a ρ m (s.centered j) (s.centered k)) (r+z) :=
  (page_X h p hm hz hj hk.X.dated (page_Y h p hm hz hk hj.Z.dated h₀)).change (by ring)

end Cut
end Triadic.Fine
