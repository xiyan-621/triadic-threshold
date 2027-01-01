import Triadic.CommonPower

/-! # Testing against the book polynomial and the odds correction -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

variable {P : Edges → Prop}

theorem Tests.book (h : l.Tests J P u v f (fun _ _ => 1)) (hs : l.Readable J)
    (hj : l.Below j J) (hp : Stable P u v) :
    l.Tests J P u v f (fun i => s.offers u v i (j i)) := by
  intro A B m H hP hm hf ρ
  have hh (r : ℕ) := Tests.power h hs hj hp r H hP hm hf ρ
  apply (((hh 0).add ((hh 1).scale (3/2))).add ((hh 2).scale (1/2))).congr
  exact Eventually.of_forall fun _ _ _ => by unfold Tower.offers bookCount shared; ring

theorem Tests.quadratic (h : l.Tests J P u v f (fun _ _ => 1)) (hs : l.Readable J)
    (hj : l.Below j J) (hp : Stable P u v) :
    l.Tests J P u v f (fun i x => quadratic (s.offers u v i (j i) x)) := by
  intro A B m H hP hm hf ρ
  have hh (r : ℕ) := Tests.power h hs hj hp r H hP hm hf ρ
  apply (((((hh 0).add ((hh 1).scale (9/4))).add ((hh 2).scale (15/8))).add
    ((hh 3).scale (3/4))).add ((hh 4).scale (1/8))).congr
  exact Eventually.of_forall fun _ _ _ => by unfold Fine.quadratic Tower.offers bookCount shared; ring

def Cancel (l : Cut s) (J : ℕ → ℕ) (U : Edges) :=
  ∀ {A B m f}, pts B ⊆ A → Class ∅ B 2 → Covered U B → l.Raw J B m →
    f ∈ B → Loose B f → l.Centre J m f → ∀ ρ, l.O (-4) (value A ∅ B ρ m)

theorem Cancel.test (h : l.Cancel J U) (u v : ℕ) (f : Edge ℕ) :
    l.Tests J (fun B => Covered U B ∧ ({u,v} : Edge ℕ) ∉ B) u v f (fun _ _ => 1) := by
  intro A B m H hP hm hf ρ
  apply (h H.dom H.ok hP.1 hm H.mem H.flat_at hf ρ).of_eq
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => mul_one _

theorem stable_absent (U : Edges) (u v : ℕ) :
    Stable (fun B => Covered U B ∧ ({u,v} : Edge ℕ) ∉ B) u v := by
  intro B a h hs ha hu hv
  refine ⟨h.1.page hs ha hu hv h.2,?_⟩
  intro he
  exact hv (mem_page ((mem_union.mp he).resolve_left h.2) hu).1

theorem Cancel.offers (h : l.Cancel J U) (hs : l.Readable J) (hj : l.Below j J)
    (H : Site A B u v f) (hu : Covered U B) (he : ({u,v} : Edge ℕ) ∉ B)
    (hm : l.Raw J B m) (hf : l.Centre J m f) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i => s.offers u v i (j i)) :=
  Tests.book (Cancel.test h u v f) hs hj (stable_absent _ _ _) H ⟨hu,he⟩ hm hf ρ

end Cut
end Triadic.Fine
