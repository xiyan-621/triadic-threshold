import Triadic.Levels

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

def without (B : Edges) (u v : ℕ) := B.erase {u,v}

structure Replacement (A R : SetOf) (B : Edges) (u v k : ℕ) (soft : Bool) : Prop where
  roots : R ⊆ A
  dom : pts B ⊆ A
  level : Level R B k soft
  mem : ({u,v} : Edge ℕ) ∈ B
  loose : Loose B {u,v}
  held : Held R (without B u v) u

structure NewPage (A R : SetOf) (D : Edges) (u v k : ℕ) : Prop where
  roots : R ⊆ A
  dom : pts D ⊆ A
  cu : u ∈ A
  cv : v ∈ A
  diff : u ≠ v
  absent : ({u,v} : Edge ℕ) ∉ D
  free : u ∉ R ∨ v ∉ R
  ok : Class R D k

variable {A R g : SetOf} {B D : Edges} {u v k a : ℕ} {b : Bool}

namespace Replacement
variable (H : Replacement A R B u v k b)
include H

theorem basic : NewPage A R (without B u v) u v k :=
  ⟨H.roots,(pts_mono (erase_subset _ _)).trans H.dom,H.dom (left_pt H.mem),
    H.dom (right_pt H.mem),distinct H.level.sound H.mem,not_mem_erase _ _,
    can_touches H.level.can H.mem,H.level.toClass.sub (erase_subset _ _)⟩

theorem open_pages (hk : 0 < k) : OpenPages R (without B u v) u v := by
  have ho : Slack R B ∨ R = ∅ := H.level.toClass.cover.symm
  intro a ha
  have hn : ¬Absorb B R {u,v} := by
    rintro ⟨G,hg,he',hc⟩
    rcases ho with h|rfl
    · exact (not_lt.mpr hc) ((h.sub hg).size ⟨_,he'⟩)
    exact False.elim (by
      have hh := H.level.bound G hg ⟨_,he'⟩
      unfold credit at hh
      omega)
  have hop := (absorb_or_open (P := ∅) (R := R) (S := R) Subset.rfl
    (by intro x hx;simp at hx) H.mem H.loose).resolve_left hn
  rw [empty_union] at hop
  obtain ⟨f,hf,hfo⟩ := hop a ha
  exact ⟨f,hf,fun he => hfo.1 (mem_erase.mp he).2,hfo.2⟩

end Replacement

namespace NewPage
variable (H : NewPage A R D u v k)
include H

theorem freeA (ha : a ∉ A) : a ∉ pts D := fun h => ha (H.dom h)

theorem add (ha : a ∉ A) (hg : g ∈ parts u v) :
    NewPage (insert a A) R (D ∪ spokes g a) u v k := by
  refine ⟨H.roots.trans (subset_insert _ _),?_,mem_insert_of_mem H.cu,
    mem_insert_of_mem H.cv,H.diff,spokes_missing H.absent (touch H.cu ha) (touch H.cv ha) hg,
    H.free,H.ok.spokes hg (H.freeA ha) (fun h => ha (H.roots h)) H.diff
      (touch H.cu ha) (touch H.cv ha) H.free⟩
  rw [on_union]
  exact union_subset (H.dom.trans (subset_insert _ _)) (spokes_inside hg H.cu H.cv a)

theorem flat (ha : a ∉ A) (hg : g ∈ parts u v) (h : Flat D) : Flat (D ∪ spokes g a) :=
  (h.push H.ok.sound (H.freeA ha) (touch H.cu ha) (touch H.cv ha) H.absent).sub
    (union_subset_union Subset.rfl (spokes_sub hg _))

theorem ink {s : Tower} {l : Cut s} {j J : ℕ → ℕ} {m : Ink s} (ha : a ∉ A)
    (hg : g ∈ parts u v) (hm : l.Mixed J D m) (hj : l.Below j J) :
    l.Mixed J (D ∪ spokes g a) (writeOn m (spokes g a) (fun i => s.X i (j i))) :=
  hm.spokes H.ok.sound H.absent (touch H.cu ha) (touch H.cv ha) (H.freeA ha) hg hj

end NewPage
end Triadic.Fine
