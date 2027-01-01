import Triadic.FactorialPages

/-! # Factorial moments away from existing labels -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem Regular.factorial (h : l.Regular J) (hj : l.Below j J) (r : ℕ)
    (p : NewPage A ∅ B u v 2) (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x =>
      fall r (s.remaining A u v i (j i) x) - (s.x i (j i)^2)^r) := by
  induction r generalizing A B m with
  | zero =>
    apply Rate.zero.of_eq
    exact Eventually.of_forall fun _ => by simp [avgPins,fall,Names.mass]
  | succ r ih =>
    obtain ⟨a,ha⟩ := A.exists_not_mem
    have hp : NewPage (insert a A) ∅ (B ∪ page u v a) u v 2 := by
      have hp := p.add ha (by simp [parts] : ({u,v} : SetOf) ∈ parts u v)
      simpa only [spokes,image_insert,image_singleton,page] using hp
    have h₁ := ih hp (hm.join hj _)
    have h₂ := h.page_factor p.dom p.ok hm p.cu p.cv p.diff p.absent hj ha ρ
    have hx := ((h.read.x_bound hj).soft.pow 2).pow r
    apply (Rate.add h₁ (hx.mulL h₂)).of_eq
    filter_upwards with i
    have he := s.extract (ρ := ρ i) ha p.cu p.cv (word_local p.dom (m i)) (j i) (fall r)
    rw [avgPins,avgPins,value,value,density,density]
    simp only [words,fall,mul_sub,mass_sub,mass_mul,he,
      show word (B ∪ page u v a) (writeOn m (page u v a) (s.edges j) i) = _ from
        funext (write_page p.diff (touch p.cu ha) (p.freeA ha) i),Tower.edges,pow_succ]
    ring

theorem Regular.book_local (h : l.Regular J) (hj : l.Below j J)
    (p : NewPage A ∅ B u v 2) (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x =>
      bookCount (s.remaining A u v i (j i) x) - two.F (s.x i (j i))) := by
  apply (((h.factorial hj 1 p hm ρ).scale 2).add ((h.factorial hj 2 p hm ρ).scale (1/2))).congr
  exact Eventually.of_forall fun _ _ _ => by simp only [fall,bookCount,two_F];ring

theorem Regular.second_local (h : l.Regular J) (hj : l.Below j J)
    (p : NewPage A ∅ B u v 2) (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x =>
      bookCount (s.remaining A u v i (j i) x)^2 - bookMoment (s.x i (j i))) := by
  have hh (r : ℕ) := h.factorial hj r p hm ρ
  apply (((((hh 1).scale 8).add ((hh 2).scale (19/2))).add ((hh 3).scale 3)).add
    ((hh 4).scale (1/4))).congr
  exact Eventually.of_forall fun _ _ _ => by rw [second_polynomial,bookMoment];ring

theorem Regular.moment (h : l.Regular J) (hj : l.Below j J) :
    l.O (-4) (fun i => mean (fun i x => probes s j i x ^ 2) i - bookMoment (s.x i (j i))) := by
  have hh := h.second_local hj starting_page (l.empty_mixed J).raw (anyPins s)
  have hh' := Pairing.to_mean hh
  have hx := (h.read.x_bound hj).soft
  have hm : l.O 0 (fun i => bookMoment (s.x i (j i))) :=
    ((((Rate.const 1).add ((hx.pow 2).scale 8)).add ((hx.pow 4).scale (19/2))).add
      ((hx.pow 6).scale 3)).add ((hx.pow 8).div 4)
  apply (hh'.sub (hm.divideN.up (by decide))).of_eq
  filter_upwards with i
  have he : mean (fun i x => probes s j i x ^ 2) i =
      endpointsAvg (s.V i) (fun x => bookCount (s.remaining {0,1} 0 1 i (j i) x)^2) := by
    apply mass_congr
    intro x hx
    have hd := s.remaining_eq hx (by decide : 0 ∈ ({0,1} : SetOf))
      (by decide : 1 ∈ ({0,1} : SetOf)) (j i)
    simp only [sdiff_self,bot_eq_empty,sum_empty,add_zero] at hd
    simp only [probes,Tower.offers,hd]
  rw [he,mean]
  simp only [endpointsAvg,mass_sub]
  have hv := eval_const (s.V i) (bookMoment (s.x i (j i)))
  unfold endpointsAvg at hv
  rw [hv]
  ring

end Cut
end Triadic.Fine
