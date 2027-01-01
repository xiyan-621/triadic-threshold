import Triadic.Wing

/-! # Repeated legs in the unique complete old path -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

variable {z : ℝ}

theorem wing_pair (h : l.Regular J) (p : Wing A D u v a)
    (hj : l.Below (fun i => j i+1) J) (hm : l.Raw J D m) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words D m) (fun i x =>
      s.X i (j i+1) (edge x {u,v}) - s.Z i (j i+1) (edge x {u,v}) -
      s.c i * (strip (s.edges j) u v a i x * (2 + s.remaining A u v i (j i) x))) := by
  have h₀ := response_pair h.read hj p.dom hm p.cu p.cv p.diff p.absent ρ
  have h₁ := (wing_book h p hj.prev hm ρ).smul l.rateC.soft
  have h₂ : l.Pairing true (-4) A ∅ ρ (words D m) (fun i _ => s.bias i (j i)) :=
    pair_direct h.read p.roots p.dom p.ok.tame (hm.major h.read) (fun _ _ => h.facts.2.2 j hj)
  apply ((h₀.add h₁).add h₂).congr
  exact Eventually.of_forall fun i x _ => by rw [Tower.X,Tower.bias];ring

theorem wing_collapse (h : l.Regular J) (p : Wing A D u v a)
    (hj : l.Timed J ε j) (hm : l.Raw J D m)
    (h₁ : l.Dated J ε (fun i => m i {u,a})) (h₂ : l.Dated J ε (fun i => m i {v,a}))
    (hh : ∀ k, l.Timed J ε k →
      l.Near ε (value A ∅ (D.erase {v,a}) ρ (writeOn m {{u,a}} (s.edges k))) z) :
    l.Near ε (avgPins A ∅ ρ (fun i x => words D m i x *
      (strip (s.edges j) u v a i x * (2 + s.remaining A u v i (j i) x))))
      ((2+two.root^2)*(two.root*z)) := by
  obtain ⟨k,hk,hg⟩ := hm.collapse_time h.read p.dom p.left hj h₁
  let n := writeOn m {{u,a}} (s.edges k)
  have hn : l.Raw J D n := hm.update hk.le _
  have hd : l.Dated J ε (fun i => n i {v,a}) := by
    simpa only [n,writeOn,if_neg (show ({v,a} : Edge ℕ) ∉ ({{u,a}} : Edges) by
      simpa using p.distinct)] using h₂
  obtain ⟨r,hr,hg'⟩ := hn.collapse_time h.read p.dom p.right hj hd
  let n' := writeOn n {{v,a}} (s.edges r)
  have hn' : l.Raw J D n' := hn.update hr.le _
  have hb : l.Near ε (value A ∅ (D.erase {v,a}) ρ n') z := by
    apply (hh k hk).of_eq
    filter_upwards with i
    rw [value,density,word_eq (B := D.erase {v,a}) (m := n' i) (n := n i)
      (fun _ hf => if_neg (by simpa using (mem_erase.mp hf).1))]
    rfl
  have hx := h.reduce p.dom p.ok hn' p.right p.loose hr
    (Eventually.of_forall fun _ => if_pos (mem_singleton_self _)) hb
  let T := fun i x => 2 + s.remaining A u v i (j i) x
  have ht : l.Controlled A ρ T := fun x hx =>
    (Rate.const 2).add (h.read.remaining_rate (ξ := x) hj.le (pin_ne hx p.cu p.cv p.diff) A)
  have he := ((hg (ht.gate j {v,a})).add (hg' ht)).add
    (h.remaining p.dom p.ok hn' p.cu p.cv p.diff p.absent hj.le ρ)
  apply (((hj.near.prec.const 2).add (hj.near.pow 2)).mul hx).replace (d := -4) _ (by decide)
  apply he.of_eq
  filter_upwards with i
  simp only [avgPins,value,density,← mass_smul,← mass_add,← mass_sub]
  apply mass_congr
  intro x _
  rw [s.strip_gate]
  dsimp only [words,T,n',n]
  ring

theorem wing_change (h : l.Regular J) (p : Wing A D u v a)
    (hj : l.Timed J ε j) (hm : l.Raw J D m)
    (h₁ : l.Dated J ε (fun i => m i {u,a})) (h₂ : l.Dated J ε (fun i => m i {v,a}))
    (hh : ∀ k, l.Timed J ε k →
      l.Near ε (value A ∅ (D.erase {v,a}) ρ (writeOn m {{u,a}} (s.edges k))) z) :
    l.Near ε (avgPins A ∅ ρ (fun i x => words D m i x *
      (s.X i (j i) (edge x {u,v}) - s.Z i (j i) (edge x {u,v})))) (z/2) := by
  rcases l.cases (fun i => j i = 0) with h₀|h₀
  · apply (hj.start h₀ (z/2)).of_eq
    filter_upwards [h₀] with i hi
    simp [avgPins,hi,s.X_zero,s.Z_zero,Names.mass]
  let k := fun i => j i-1
  have hk : ∀ᶠ i in l.L, k i+1 = j i := h₀.mono fun _ hi => Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
  have ht : l.Timed J ε (fun i => k i+1) := hj.eq hk
  have hp := wing_collapse h p (ht.prev h) hm h₁ h₂ hh
  apply ((hj.near.prec.c.mul hp).change (b := z/2) (by
    have he := congrArg (fun q => q*z) beta_root
    unfold beta at he
    linarith only [he])).replace (d := -4) _ (by decide)
  apply Rate.of_eq (wing_pair h p ht.le hm ρ)
  filter_upwards [hk] with i hi
  simp only [avgPins,hi,← mass_smul,← mass_sub]
  exact mass_congr fun _ _ => by ring

end Cut
end Triadic.Fine
