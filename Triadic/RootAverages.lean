import Triadic.PairIntegral

/-! # The wedge and the four-cycle in the response average -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem empty_class : Class ∅ ∅ 2 := by
  refine ⟨by simp [Sound],(empty_slack _).can,.inr (empty_slack _),.inl rfl,by decide,?_⟩
  rintro H h ⟨e,he⟩
  exact (not_mem_empty _ (h he)).elim

theorem starting_page : NewPage {0,1} ∅ ∅ 0 1 2 :=
  ⟨empty_subset _,by intro a ha;simp at ha,by decide,by decide,by decide,by decide,
    .inl (by decide),empty_class⟩

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {g h : SetOf} {d : ℤ}

theorem empty_mixed (l : Cut s) (J : ℕ → ℕ) : l.Mixed J ∅ (blank s) :=
  fun _ he => (not_mem_empty _ he).elim

theorem Counts.one (hc : l.Counts J ∅ 2 true d) (hj : l.Below j J)
    (hg : g ∈ parts 0 1) :
    l.Pairing true d {0,1} ∅ (anyPins s) (words ∅ (blank s))
      (legOne {0,1} g (s.centered j)) := by
  have p := starting_page
  have ha : 2 ∉ ({0,1} : SetOf) := by decide
  have q := p.add ha hg
  have hne : (∅ ∪ spokes g 2).Nonempty := by
    obtain ⟨u,hu⟩ := part_ne hg
    exact ⟨{u,2},mem_union_right _ (mem_image_of_mem _ hu)⟩
  exact leg_one_fill p.roots p.dom ha (part_sub hg)
    (hc q.roots q.dom ⟨q.ok,by simp⟩ hne (p.ink ha hg (l.empty_mixed J) hj) (anyPins s))

theorem Counts.two (hc : l.Counts J ∅ 2 true d) (hj : l.Below j J)
    (hg : g ∈ parts 0 1) (hh : h ∈ parts 0 1) :
    l.Pairing true d {0,1} ∅ (anyPins s) (words ∅ (blank s))
      (legTwo {0,1} g h (s.centered j)) := by
  have p := starting_page
  have ha : 2 ∉ ({0,1} : SetOf) := by decide
  have hb : 3 ∉ (insert 2 ({0,1} : SetOf)) := by decide
  have q := p.add ha hg
  have r := q.add hb hh
  have hne : (∅ ∪ spokes g 2 ∪ spokes h 3).Nonempty := by
    obtain ⟨u,hu⟩ := part_ne hh
    exact ⟨{u,3},mem_union_right _ (mem_image_of_mem _ hu)⟩
  exact leg_two_fill p.roots p.dom ha hb (part_sub hg) (part_sub hh)
    (hc r.roots r.dom ⟨r.ok,by simp⟩ hne
      (q.ink hb hh (p.ink ha hg (l.empty_mixed J) hj) hj) (anyPins s))

theorem Counts.polynomial (hc : l.Counts J ∅ 2 true d) (hs : l.Readable J)
    (hj : l.Below j J) : l.O d (mean (fun i => s.freshPart {0,1} 0 1 i (j i))) := by
  have hx := (hs.x_bound hj).soft
  have h₁ := (((hc.one hj (g := {0}) (by decide)).smul hx).add
    ((hc.one hj (g := {1}) (by decide)).smul hx)).add (hc.one hj (g := {0,1}) (by decide))
  let F := fun (i : ℕ) (x : Map (s.V i)) (g r : SetOf) =>
    (coeff g (s.x i (j i)) * coeff r (s.x i (j i))) * legTwo {0,1} g r (s.centered j) i x
  have h₂ := Pairing.sum (S := parts 0 1) (F := fun i x g => ∑ r ∈ parts 0 1, F i x g r)
    fun g hg => Pairing.sum (S := parts 0 1) (F := fun i x => F i x g)
      fun r hr => (hc.two hj hg hr).smul
        (((hs.coeff_rate hj g).mulR (hs.coeff_rate hj r)).soft)
  have hh := (h₁.smul (hs.lin_rate hj).soft).add (h₂.smul (l.rateC.div 2).soft)
  apply Pairing.to_mean
  apply hh.congr
  refine Eventually.of_forall fun i x _ => ?_
  rw [Tower.freshPart,s.first_eq i j _ _ (by decide : (0:ℕ) ≠ 1),
    s.second_eq i j _ _ (by decide : (0:ℕ) ≠ 1)]

theorem Readable.F (hs : l.Readable J) (hj : l.Below j J) :
    l.H 0 (fun i => two.F (s.x i (j i))) := by
  have hx := hs.x_bound hj
  simp_rw [two_F]
  exact ((Rate.const 1).add ((hx.pow 2).scale 2)).add ((hx.pow 4).div 2)

theorem Readable.mean_offers (hs : l.Readable J) (hj : l.Below j J)
    (hc : l.Counts J ∅ 2 true d) (hd : -8 ≤ d) :
    l.O d (fun i => s.c i * mean (probes s j) i - s.c i * two.F (s.x i (j i))) := by
  have hh := hc.polynomial hs hj
  have hf : l.O (-8) (mean (fun i => s.finitePart {0,1} 0 1 i (j i))) :=
    on_mean fun x hx => hs.finite_rate (ξ := x) hj (mean_ne hx) _
  have h₁ := (l.rateC.soft.mulR (hs.F hj).soft).divideN
  apply ((hh.add (hf.up hd)).sub (h₁.up hd)).of_eq
  refine Eventually.of_forall fun i => ?_
  have he : s.c i * mean (probes s j) i = endpointsAvg (s.V i) (fun _ =>
        s.c i * two.F (s.x i (j i))) + mean (fun i => s.freshPart {0,1} 0 1 i (j i)) i +
      mean (fun i => s.finitePart {0,1} 0 1 i (j i)) i := by
    unfold mean endpointsAvg
    rw [← mass_smul,← mass_add,← mass_add]
    refine mass_congr fun x hx => ?_
    have he := s.remaining_eq hx (by decide : 0 ∈ ({0,1} : SetOf))
      (by decide : 1 ∈ ({0,1} : SetOf)) (j i)
    simp only [sdiff_self,bot_eq_empty,sum_empty,add_zero] at he
    rw [probes,Tower.offers,he,s.fresh_eq hx]
  rw [he,eval_const]
  ring

end Cut
end Triadic.Fine
