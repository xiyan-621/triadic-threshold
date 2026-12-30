import Triadic.Closure

/-! Exact finite laws from the closure restricted to a target graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {G H : Graph V} {S T : Cert V}

def localTrials (A : Palette) (G : Graph V) :=
  (coords V A).filter fun i => i.1 ∈ G

def localGraph (A : Palette) (G : Graph V) (S : Cert V) :=
  graph A (S ∩ localTrials A G)

def escapes (A : Palette) (G H : Graph V) :=
  (localTrials A G).filter fun i => eligible A H i

theorem escape_sub (A : Palette) (G H : Graph V) :
    escapes A G H ⊆ coords V A :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem local_mono (A : Palette) (S : Cert V) (h : H ⊆ G) :
    localGraph A H S ⊆ localGraph A G S := by
  apply graph_mono
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  obtain ⟨hk,he⟩ := mem_filter.mp hj
  exact mem_inter.mpr ⟨hi,mem_filter.mpr ⟨hk,h he⟩⟩

theorem local_sub (A : Palette) (G : Graph V) (S : Cert V) :
    localGraph A G S ⊆ G := by
  intro e he
  obtain ⟨t,h⟩ := mem_graph.mp he
  cases t with
  | zero => exact False.elim h
  | succ t =>
    obtain ⟨r,_,hr,_⟩ := h
    exact (mem_filter.mp (mem_inter.mp hr).2).2

theorem local_keep (h : graph A S ⊆ H) : graph A S ⊆ localGraph A H S := by
  suffices hh : ∀ t, ∀ e ∈ round A ↑S t, e ∈ localGraph A H S by
    intro e he
    obtain ⟨t,ht⟩ := mem_graph.mp he
    exact hh t _ ht
  intro t
  induction t with
  | zero => exact fun _ he => False.elim he
  | succ t ih =>
    intro e he
    have eh := h (mem_graph.mpr ⟨_,he⟩)
    obtain ⟨r,hr,ha,hp⟩ := he
    refine mem_graph.mpr (Obtained.grow hr ?_ fun f hf => mem_graph.mp (ih _ (hp f hf)))
    exact mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_coords.mpr hr,eh⟩⟩

theorem local_full (A : Palette) (S : Cert V) :
    localGraph A (allPairs V) S = graph A S :=
  Subset.antisymm (graph_mono _ inter_subset_left) (local_keep (filter_subset _ _))

theorem local_law (hd : H ⊆ G) :
    localGraph A G S = H ↔ localGraph A H S = H ∧ ¬touches (escapes A G H) S := by
  constructor
  · intro h
    constructor
    · apply Subset.antisymm (local_sub _ _ _)
      have hh := local_keep (A := A) (S := S ∩ localTrials A G) (H := H) h.le
      apply h.ge.trans (hh.trans (graph_mono _ ?_))
      exact inter_subset_inter inter_subset_left (Subset.refl _)
    · intro hu
      obtain ⟨i,hi,hsi⟩ := touches_iff.mp hu
      obtain ⟨hi,hl,hmiss,hw⟩ := mem_filter.mp hi
      apply hmiss
      apply h.le
      apply mem_graph.mpr
      have ht : (i.1,i.2) ∈ S ∩ localTrials A G := mem_inter.mpr ⟨hsi,hi⟩
      exact Obtained.grow hl ht (fun f hf => mem_graph.mp (h.ge (hw hf)))
  rintro ⟨h,hb⟩
  have hu : ¬ ∃ i ∈ S ∩ localTrials A G, eligible A (localGraph A H S) i := by
    rintro ⟨i,hi,he⟩
    rw [h] at he
    obtain ⟨hs,ht⟩ := mem_inter.mp hi
    exact hb (touches_iff.mpr ⟨i,mem_filter.mpr ⟨ht,he⟩,hs⟩)
  refine Subset.antisymm ?_ (h.ge.trans (local_mono _ _ hd))
  have ht := stationary (A := A) (S := S ∩ localTrials A H) hu
    (Subset.refl (S ∩ localTrials A G))
  exact (graph_mono _ subset_union_right).trans (ht.le.trans h.le)

end Triadic
