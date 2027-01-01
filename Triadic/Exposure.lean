import Triadic.EscapeCount
import Triadic.Adaptive

/-!
# Adaptive exposure, one trial at a time

An observation consists of known successful trial coordinates S and remaining
coordinates I. A trial may only be asked after its premises hold and while its
spine is absent. This invariant makes a successful step add exactly one spine.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V} {e : Edge V}

inductive Observed (A : Palette) : Cert V → Cert V → Prop
  | start : Observed A ∅ (coords V A)
  | miss {S I : Cert V} {i : Trial V} (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i) :
      Observed A S (I.erase i)
  | add {S I : Cert V} {i : Trial V} (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i) :
      Observed A (insert i S) (I.erase i)

theorem support_graph (A : Palette) (S : Cert V) : graph A S ⊆ targets S := by
  intro e he
  obtain ⟨t,ht⟩ := mem_graph.mp he
  cases t with
  | zero => exact False.elim ht
  | succ t =>
    obtain ⟨r,_,hr,_⟩ := ht
    exact mem_image.mpr ⟨(e,r),hr,rfl⟩

theorem graph_start (A : Palette) : graph (V := V) A ∅ = ∅ := by
  refine Subset.antisymm ?_ (empty_subset _)
  exact (support_graph _ _).trans (by simp [targets])

namespace Observed

theorem exact_support (h : Observed A S I) : graph A S = targets S := by
  induction h with
  | start => simp [graph_start,targets]
  | miss _ _ _ ih => exact ih
  | @add S I i _ _ he ih =>
    apply Subset.antisymm (support_graph _ _)
    rw [targets,image_insert,← show graph A S = S.image Prod.fst from ih]
    exact insert_subset (fires he) (graph_mono _ (subset_insert _ _))

theorem increase (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i) :
    graph A (insert i S) = insert i.1 (graph A S) := by
  rw [(h.add hi he).exact_support,h.exact_support, targets,targets,image_insert]

theorem next_size (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i) :
    (graph A (insert i S)).card = (graph A S).card + 1 := by
  rw [h.increase hi he,card_insert_of_not_mem he.2.1]

theorem untested (h : Observed A S I) : I ⊆ coords V A := by
  induction h with
  | start => exact Subset.refl _
  | miss _ _ _ ih | add _ _ _ ih => exact (erase_subset _ _).trans ih

theorem premises (h : Observed A S I) {j : Trial V} (hj : j ∈ coords V A)
    (hn : j ∉ I) : links j.1 j.2.1 ⊆ graph A S := by
  induction h with
  | start => exact False.elim (hn hj)
  | @miss S I i _ _ he ih =>
    by_cases h : j = i
    · subst j; exact he.2.2
    exact ih (fun h' => hn (mem_erase.mpr ⟨h,h'⟩))
  | @add S I i _ _ he ih =>
    apply Subset.trans _ (graph_mono _ (subset_insert _ _))
    by_cases h : j = i
    · subst j; exact he.2.2
    exact ih (fun h' => hn (mem_erase.mpr ⟨h,h'⟩))

end Observed

def asked (A : Palette) (I : Cert V) (e : Edge V) :=
  (coords V A \ I).filter fun j => j.1 = e

def offered (A : Palette) (G : Graph V) (e : Edge V) :=
  (coords V A).filter fun j => j.1 = e ∧ links j.1 j.2.1 ⊆ G

theorem Observed.asked_sub (h : Observed A S I) (e : Edge V) :
    asked A I e ⊆ offered A (graph A S) e := by
  intro j hj
  obtain ⟨ht,he⟩ := mem_filter.mp hj
  obtain ⟨hc,hn⟩ := mem_sdiff.mp ht
  exact mem_filter.mpr ⟨hc,he,h.premises hc hn⟩

theorem Observed.all_asked (h : Observed A S I) (hd : ¬ ∃ i ∈ I, eligible A (graph A S) i)
    (hn : e ∉ graph A S) : asked A I e = offered A (graph A S) e := by
  refine Subset.antisymm (h.asked_sub e) ?_
  intro j hj
  obtain ⟨hc,he,hj⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,fun hm => hd ⟨j,hm,?_,?_,hj⟩⟩,he⟩
  · exact mem_coords.mp hc
  · rwa [he]

end Triadic
