import Triadic.Echo

/-! # Using a stronger precision after a strict increase in credit -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {j J : ℕ → ℕ} {A R g h : SetOf} {B D : Edges}
  {k u v : ℕ} {t b : Bool} {d : ℤ} {m : Ink s}

structure Rises (l : Cut s) (J : ℕ → ℕ) (R : SetOf) (B : Edges) (k : ℕ)
    (t : Bool) (d : ℤ) : Prop where
  above : l.Above J R k t d (credit R B)
  raise : ∀ {D}, Class R D k → (Flat B → Flat D) → credit R B < credit R D → Level R D k t

theorem Rises.one (h : l.Rises J R B k t d) (H : Replacement A R B u v k b)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below j J) (hg : g ∈ parts u v)
    (hv : Held R (without B u v) v ∨ g ≠ {u}) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (legOne A g (s.centered j)) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  have p := H.basic
  have q := p.add ha hg
  have hc := credit_single H.mem H.held (a := a) (fun h => ha (H.dom h))
    (fun h => ha (H.roots h)) hg hv
  have hl := Rises.raise h q.ok (fun hf => p.flat ha hg (hf.sub (erase_subset _ _))) hc
  exact leg_one_fill H.roots p.dom ha ((part_sub hg).trans (pair_in p.cu p.cv))
    (h.1 q.roots q.dom hl hc (p.ink ha hg hm hj) ρ)

theorem Rises.two (h₀ : l.Rises J R B k t d) (H : Replacement A R B u v k b)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below j J) (hg : g ∈ parts u v)
    (hh : h ∈ parts u v) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (legTwo A g h (s.centered j)) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  obtain ⟨b,hb⟩ := (insert a A).exists_not_mem
  have hb' : b ∉ A := fun h => hb (mem_insert_of_mem h)
  have p := H.basic
  have q := p.add ha hg
  have r := q.add hb hh
  have hc := credit_two H.mem H.held (a := a) (b := b) (fun h => ha (H.dom h))
    (fun h => hb' (H.dom h)) (ne_of_mem_of_not_mem (mem_insert_self _ _) hb)
    (fun h => ha (H.roots h)) (fun h => hb' (H.roots h)) hg hh
  have hl := Rises.raise h₀ r.ok
    (fun hf => q.flat hb hh (p.flat ha hg (hf.sub (erase_subset _ _)))) hc
  exact leg_two_fill H.roots p.dom ha hb ((part_sub hg).trans (pair_in p.cu p.cv))
    ((part_sub hh).trans (pair_in p.cu p.cv))
    (h₀.1 r.roots r.dom hl hc (q.ink hb hh (p.ink ha hg hm hj) hj) ρ)

theorem Rises.leaf (h : l.Rises J R B k t d)
    (H : Replacement A R B u v k b) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (fun i x =>
      legOne A {u} (s.centered j) i x - lag A R (without B u v) u v (s.centered j) i x) := by
  by_cases he : Held R (without B u v) v
  · simpa only [lag,if_pos he,sub_zero] using
      h.one H hm hj (g := {u}) (by simp [parts]) (.inl he) ρ
  have hh := not_or.mp he
  have hu : u ∈ A.erase v := mem_erase.mpr ⟨H.basic.diff,H.basic.cu⟩
  have hD : pts (without B u v) ⊆ A.erase v := subset_erase.mpr ⟨H.basic.dom,hh.2⟩
  apply Rate.of_eq Rate.zero
  refine Eventually.of_forall fun i => ?_
  have h₁ := leaf_swap (ρ := ρ i) (f := fun x z => s.centered j i (duo (x u) z))
    H.roots H.basic.cv hh.1 (word_local hD (m i))
    (fun z x y hh => by dsimp only;rw [hh u hu])
  simp only [avgPins,words,legOne,leg_one,lag,if_neg he,mul_sub,mass_sub,edge_duo]
  simp_rw [show ∀ x, leg {u} (s.centered j i) x =
    fun z => s.centered j i (duo (x u) z) from fun x => funext (leg_one _ _ x)]
  rw [h₁]
  simp only [Tower.dilute,mul_left_comm (word _ _ _) (_ - _ : ℝ),mass_smul,sub_self]

theorem Rises.T₁ (h : l.Rises J R B k t d) (hs : l.Readable J)
    (H : Replacement A R B u v k b) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (fun i x =>
      s.T1 A u v i (j i) x - s.x i (j i)*lag A R (without B u v) u v (s.centered j) i x) := by
  have hx : l.Rate t 0 (fun i => s.x i (j i)) := (hs.x_bound hj).any
  have h₁ := (h.leaf H hm hj ρ).smul hx
  have h₂ := (h.one H hm hj (g := {v}) (by simp [parts]) (.inr (by
    simp [H.basic.diff.symm])) ρ).smul hx
  have h₃ := h.one H hm hj (g := {u,v}) (by simp [parts]) (.inr (by
    intro h
    exact H.basic.diff.symm (mem_singleton.mp (h ▸ (show v ∈ ({u,v} : SetOf) by simp))))) ρ
  apply ((h₁.add h₂).add h₃).congr
  refine Eventually.of_forall fun i x _ => ?_
  rw [s.first_eq i j _ _ H.basic.diff]
  ring

theorem Rises.T₂ (h : l.Rises J R B k t d) (hs : l.Readable J)
    (H : Replacement A R B u v k b) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (fun i => s.T2 A u v i (j i)) := by
  let F := fun (i : ℕ) (x : Map (s.V i)) (g r : SetOf) =>
    (coeff g (s.x i (j i)) * coeff r (s.x i (j i))) * legTwo A g r (s.centered j) i x
  have ht := Pairing.sum (S := parts u v) (F := fun i x g => ∑ r ∈ parts u v, F i x g r)
    fun g hg => Pairing.sum (S := parts u v) (F := fun i x => F i x g)
      fun r hr => (h.two H hm hj hg hr ρ).smul
        (((hs.coeff_rate hj g).mulR (hs.coeff_rate hj r)).any (b := t))
  exact ht.congr (Eventually.of_forall fun i x _ => s.second_eq i j A x H.basic.diff)

theorem Rises.polynomial (h : l.Rises J R B k t d) (hs : l.Readable J)
    (H : Replacement A R B u v k b) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m) (fun i x =>
      s.freshPart A u v i (j i) x -
        s.back A R (without B u v) v i (j i)*s.centered j i (edge x {u,v})) := by
  apply (((h.T₁ hs H hm hj ρ).smul (hs.lin_rate hj).any).add
    ((h.T₂ hs H hm hj ρ).smul (l.rateC.div 2).any)).congr
  refine Eventually.of_forall fun i x _ => ?_
  unfold Tower.freshPart Tower.back Tower.a lag
  split <;> ring

end Cut
end Triadic.Fine
