import Triadic.Closure

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {G H : Graph V}
  {S I : Cert V} {i : Trial V} {x y : V}

def row (G : Graph V) (x : V) : Finset V :=
  univ.filter fun y => ({x,y} : Edge V) ∈ G

@[simp] theorem mem_row : y ∈ row G x ↔ ({x,y} : Edge V) ∈ G := by simp [row]

theorem row_comm : y ∈ row G x ↔ x ∈ row G y := by rw [mem_row,mem_row,pair_comm]

theorem row_mono (x : V) (h : G ⊆ H) : row G x ⊆ row H x :=
  fun _ hy => mem_row.mpr (h (mem_row.mp hy))

theorem row_self (h : Sound G) (x : V) : x ∉ row G x := by
  intro hx
  have hh := h _ (mem_row.mp hx)
  simp at hh

theorem graph_sound (A : Palette) (S : Cert V) : Sound (graph A S) :=
  fun _ h => obtained_size (mem_graph.mp h)

theorem fires_row (h : eligible A (graph A S) i) (hi : x ∈ i.1) :
    (row (graph A S) x).card + 1 ≤ (row (graph A (insert i S)) x).card := by
  have eq : ∃ y, ({x,y} : Edge V) = i.1 := by
    obtain ⟨a,b,_,he⟩ := card_eq_two.mp h.1.1
    rw [he] at hi ⊢
    rcases mem_insert.mp hi with rfl|hs
    · exact ⟨b,rfl⟩
    · exact ⟨a, by rw [mem_singleton.mp hs,pair_comm]⟩
  obtain ⟨y,hy⟩ := eq
  have hn : y ∉ row (graph A S) x := by rw [mem_row,hy];exact h.2.1
  have hm : y ∈ row (graph A (insert i S)) x := by rw [mem_row,hy];exact fires h
  have hh := card_le_card (insert_subset hm (row_mono x (graph_mono A (subset_insert i S))))
  rwa [card_insert_of_not_mem hn] at hh

/-- All currently available trials for missing edges incident to x, restricted to I. -/
def remaining (A : Palette) (I : Cert V) (G : Graph V) (x : V) :=
  I.filter fun i => x ∈ i.1 ∧ eligible A G i

omit [Fintype V] in
theorem remaining_erase (A : Palette) (G : Graph V) (I : Cert V) (i : Trial V) (x : V) :
    (remaining A I G x).card ≤ (remaining A (I.erase i) G x).card + 1 := by
  have sub : remaining A I G x ⊆ insert i (remaining A (I.erase i) G x) := by
    intro j hj
    obtain ⟨hj,hg⟩ := mem_filter.mp hj
    by_cases eq : j = i
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,hj⟩,hg⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

omit [Fintype V] in
theorem remaining_skip (A : Palette) (G : Graph V) (I : Cert V)
    (hi : x ∉ i.1) : remaining A I G x = remaining A (I.erase i) G x := by
  ext j
  simp only [remaining,mem_filter,mem_erase]
  exact ⟨fun ⟨h,hx,g⟩ => ⟨⟨fun he => hi (he ▸ hx),h⟩,hx,g⟩,fun h => ⟨h.1.2,h.2⟩⟩

omit [Fintype V] in
theorem remaining_empty (h : ¬ ∃ i ∈ I, eligible A G i) (x : V) :
    remaining A I G x = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  exact fun i hi => h ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩

end Triadic
