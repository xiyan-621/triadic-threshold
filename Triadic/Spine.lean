import Triadic.GateAverage

/-! # Retaining a distinguished edge outside all triangles -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Covered (U B : Edges) := ∀ e ∈ B, e ∈ U ∨ Loose B e

structure Site (A : SetOf) (B : Edges) (u v : ℕ) (f : Edge ℕ) : Prop where
  dom : pts B ⊆ A
  ok : Class ∅ B 2
  cu : u ∈ A
  cv : v ∈ A
  diff : u ≠ v
  mem : f ∈ B
  other : f ≠ {u,v}
  loose : Loose (insert {u,v} B) f

variable {A : SetOf} {B D U : Edges} {e f : Edge ℕ} {u v a : ℕ}

theorem Covered.sub (h : Covered U B) (hd : D ⊆ B) : Covered U D :=
  fun _ he => (h _ (hd he)).imp_right fun h' => h'.sub hd

theorem Covered.remove (h : Covered U B) (e : Edge ℕ) : Covered (U.erase e) (B.erase e) := by
  intro f hf
  exact (h.sub (erase_subset e B) f hf).imp_left fun h' =>
    mem_erase.mpr ⟨(mem_erase.mp hf).1,h'⟩

theorem Covered.page (h : Covered U B) (hs : Sound B) (ha : a ∉ pts B)
    (hua : u ≠ a) (hva : v ≠ a) (he : ({u,v} : Edge ℕ) ∉ B) :
    Covered U (B ∪ Names.page u v a) := by
  intro f hf
  rcases mem_union.mp hf with hf'|hf'
  · exact (h f hf').imp_right fun hl => hl.push hf' hs (ne_of_mem_of_not_mem hf' he) ha
  right
  simp only [Names.page,mem_insert,mem_singleton] at hf'
  rcases hf' with rfl|rfl
  · exact loose_new_left hs ha hua hva he
  rw [show Names.page u v a = Names.page v u a from pair_comm _ _]
  exact loose_new_left hs ha hva hua (by rwa [pair_comm])

theorem on_insert_edge (hb : pts B ⊆ A) (he : e ⊆ A) : pts (insert e B) ⊆ A := by
  intro w hw
  obtain ⟨g,hg,hwg⟩ := mem_pts.mp hw
  rcases mem_insert.mp hg with rfl|hg
  · exact he hwg
  exact hb (pts_edge hg hwg)

theorem sound_insert_edge (hs : Sound B) (huv : u ≠ v) : Sound (insert {u,v} B) := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact card_pair huv
  exact hs _ he

namespace Site
variable (h : Site A B u v f)
include h

theorem flat_at : Loose B f := h.loose.sub (subset_insert _ _)

theorem fresh (ha : a ∉ A) : Site (insert a A) (B ∪ page u v a) u v f := by
  have hb := fun h' => ha (h.dom h')
  have hp := page_in (A := insert a A) (mem_insert_of_mem h.cu) (mem_insert_of_mem h.cv)
    (mem_insert_self a A)
  refine ⟨?_,h.ok.push hb (not_mem_empty _) h.diff (touch h.cu ha) (touch h.cv ha)
    (.inl (not_mem_empty _)),mem_insert_of_mem h.cu,mem_insert_of_mem h.cv,h.diff,
    mem_union_left _ h.mem,h.other,?_⟩
  · rw [on_union]
    exact union_subset (h.dom.trans (subset_insert _ _)) hp
  rw [← insert_union]
  exact h.loose.push (mem_insert_of_mem h.mem) (sound_insert_edge h.ok.sound h.diff)
    h.other (fun he => ha (on_insert_edge h.dom (pair_in h.cu h.cv) he))

theorem avoids (h₁ : ({u,a} : Edge ℕ) ∈ B) (h₂ : ({v,a} : Edge ℕ) ∈ B) :
    f ≠ {u,a} ∧ f ≠ {v,a} := by
  constructor
  · intro he
    exact h.loose u a he v (mem_insert_self _ _) (mem_insert_of_mem (by rwa [pair_comm]))
  intro he
  exact h.loose v a he u (by rw [pair_comm v u];exact mem_insert_self _ _)
    (mem_insert_of_mem (by rwa [pair_comm]))

end Site
end Triadic.Fine
