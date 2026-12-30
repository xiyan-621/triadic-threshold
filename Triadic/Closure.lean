import Triadic.Median

/-!
# Finite closure and adaptive queries

S contains already known successes. I is the set of unqueried coordinates.
Only rules that can add a missing edge to the present closure are queried.
No assumptions on how the next eligible coordinate is chosen are needed.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S T I : Cert V} {i : Trial V} {e : Edge V}

def graph (A : Palette) (S : Cert V) : Graph V :=
  (allPairs V).filter fun e => Obtained A ↑S e

omit [Fintype V] in
theorem obtained_size {ω : Set (Trial V)} (h : Obtained A ω e) : e.card = 2 := by
  obtain ⟨t,ht⟩ := h
  cases t with
  | zero => exact False.elim ht
  | succ t => exact ht.choose_spec.1.1

@[simp] theorem mem_graph : e ∈ graph A S ↔ Obtained A ↑S e := by
  rw [graph,mem_filter,mem_allPairs]
  exact ⟨And.right,fun h => ⟨obtained_size h,h⟩⟩

theorem graph_mono (A : Palette) (hst : S ⊆ T) : graph A S ⊆ graph A T :=
  fun _ h => mem_graph.mpr ((mem_graph.mp h).mono (coe_subset.mpr hst))

theorem graph_iff : graph A S = allPairs V ↔ Propagates (V := V) A ↑S := by
  rw [propagates_iff]
  constructor
  · intro h e he
    exact mem_graph.mp (h.symm ▸ mem_allPairs.mpr he)
  · intro h
    ext e
    rw [mem_graph,mem_allPairs]
    exact ⟨obtained_size, h e⟩

def eligible (A : Palette) (G : Graph V) (i : Trial V) :=
  Legal A i.1 i.2 ∧ i.1 ∉ G ∧ links i.1 i.2.1 ⊆ G

theorem fires (hi : eligible A (graph A S) i) :
    i.1 ∈ graph A (insert i S) := by
  apply mem_graph.mpr
  refine Obtained.grow hi.1 (mem_insert_self _ _) fun f hf => ?_
  exact (mem_graph.mp (hi.2.2 hf)).mono (coe_subset.mpr (subset_insert _ _))

theorem graph_grows (hi : eligible A (graph A S) i) :
    (graph A S).card + 1 ≤ (graph A (insert i S)).card := by
  have H := card_le_card (insert_subset (fires hi) (graph_mono A (subset_insert i S)))
  rwa [card_insert_of_not_mem hi.2.1] at H

theorem stationary (h : ¬ ∃ i ∈ I, eligible A (graph A S) i) (ht : T ⊆ I) :
    graph A (S ∪ T) = graph A S := by
  refine Subset.antisymm ?_ (graph_mono A subset_union_left)
  suffices aux : ∀ t, ∀ f ∈ round A ↑(S ∪ T) t, f ∈ graph A S by
    intro e he
    obtain ⟨t,hf⟩ := mem_graph.mp he
    exact aux t e hf
  intro t
  induction t with
  | zero => exact fun _ he => False.elim he
  | succ t ih =>
    rintro e ⟨r,hr,hact,hpre⟩
    have hs : links e r.1 ⊆ graph A S := fun f hf => ih f (hpre f hf)
    rcases mem_union.mp hact with hx|hx
    · exact mem_graph.mpr (Obtained.grow hr hx (fun f hf => mem_graph.mp (hs hf)))
    · by_contra hn
      exact h ⟨(e,r),ht hx,hr,hn,hs⟩

/-- Expected score of the final graph from a specified partial observation. -/
def score (A : Palette) (S I : Cert V) (p : ℝ) (f : Graph V → ℝ) :=
  avg I p (fun T => f (graph A (S ∪ T)))

theorem score_split (A : Palette) (S : Cert V) (hi : i ∈ I) (p : ℝ) (f : Graph V → ℝ) :
    score A S I p f = (1-p)*score A S (I.erase i) p f +
      p*score A (insert i S) (I.erase i) p f := by
  unfold score
  let g := fun T => f (graph A (S ∪ T))
  have he := avg_insert (not_mem_erase i I) p g
  have eq : avg I p g = avg (insert i (I.erase i)) p g := by rw [insert_erase hi]
  refine eq.trans (Eq.trans ?_ (he.trans ?_))
  · congr 4
    exact Subsingleton.elim _ _
  · unfold g
    congr 3
    funext T
    congr 2
    ext t
    simp [or_left_comm,or_comm,or_assoc]

theorem score_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Graph V → ℝ} (h : ∀ G, f G ≤ g G) :
    score A S I p f ≤ score A S I p g :=
  avg_mono hp hp' fun _ => h _

theorem score_end (h : ¬ ∃ i ∈ I, eligible A (graph A S) i) (p : ℝ) (f : Graph V → ℝ) :
    score A S I p f = f (graph A S) := by
  rw [score,← avg_const I p (f (graph A S))]
  unfold avg
  exact sum_congr rfl fun T hT => by simp only [stationary h (mem_powerset.mp hT)]

theorem score_empty (A : Palette) (I : Cert V) (p : ℝ) (f : Graph V → ℝ) :
    score A ∅ I p f = avg I p (fun T => f (graph A T)) := by simp [score]

theorem score_mul (A : Palette) (S I : Cert V) (p c : ℝ) (f : Graph V → ℝ) :
    score A S I p (fun G => c * f G) = c * score A S I p f :=
  avg_mul _ _ _ _

end Triadic
