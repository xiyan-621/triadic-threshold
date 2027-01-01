import Triadic.FineInsert

/-!
# Classification of potential first-order collisions

If deleting uv, then adjoining va, puts every edge other than ua
in a triangle, the original graph contains two complete rows with
ends v and a. In particular its credit is at most four.
-/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

variable {A : SetOf} {B D : Edges} {u v a w : ℕ}

theorem rows_credit (hva : v ≠ a)
    (h : ∀ w ∈ pts B \ {v,a}, ({v,w} : Edge ℕ) ∈ B ∧ ({a,w} : Edge ℕ) ∈ B) :
    credit ∅ B ≤ 4 := by
  let S := pts B \ {v,a}
  have hs : S.biUnion (page v a) ⊆ B := by
    intro e he
    obtain ⟨w,hw,he⟩ := mem_biUnion.mp he
    simp only [page,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact (h w hw).1
    exact (h w hw).2
  have hd : (S : Set ℕ).PairwiseDisjoint (page v a) := by
    intro x hx y _ hxy
    exact disjoint_left.mpr fun _ he he' => leg_disjoint (mem_sdiff.mp hx).2 hxy he he' rfl
  have he : (S.biUnion (page v a)).card = S.card*2 := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _ ∈ S, 2 := sum_congr rfl fun w hw =>
        page_card hva (touch (mem_insert_self _ _) (mem_sdiff.mp hw).2)
      _ = _ := by simp
  have h₁ := he.symm.le.trans (card_le_card hs)
  have h₂ : (pts B).card ≤ (pts B \ {v,a}).card + ({v,a} : SetOf).card :=
    (card_le_card (show pts B ⊆ pts B \ {v,a} ∪ {v,a} by
      intro x hx; by_cases hh : x ∈ ({v,a} : SetOf)
      · exact mem_union_right _ hh
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩))).trans (card_union_le _ _)
  rw [card_pair hva] at h₂
  rw [credit,sdiff_empty]
  unfold S at h₁
  omega

theorem outside_loose (hf : Flat B) (hw : w ∉ ({v,a} : Edge ℕ))
    (hn : ¬ (({v,w} : Edge ℕ) ∈ B ∧ ({a,w} : Edge ℕ) ∈ B))
    {e : Edge ℕ} (he : e ∈ B) (hwe : w ∈ e) : Loose (insert {v,a} B) e := by
  intro b c heq d hb' hc'
  subst e
  rcases mem_insert.mp hb' with hb|hb <;> rcases mem_insert.mp hc' with hc|hc
  · have h₁ := endpoints_cases hb
    have h₂ := endpoints_cases hc
    simp only [mem_insert,mem_singleton] at hw hwe
    omega
  · have hw' : w = c := (mem_insert.mp hwe).resolve_left (by
      rintro rfl;exact hw (hb ▸ mem_insert_self _ _))
      |> mem_singleton.mp
    subst c
    rw [pair_comm] at hc
    apply hn
    rcases endpoints_cases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨he,hc⟩
    exact ⟨hc,he⟩
  · have hw' : w = b := (mem_insert.mp hwe).resolve_right (by
      intro h;obtain rfl := mem_singleton.mp h;exact hw (hc ▸ mem_insert_self _ _))
    subst b
    rw [pair_comm] at he hb
    apply hn
    rcases endpoints_cases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨he,hb⟩
    exact ⟨hb,he⟩
  exact hf _ he _ _ rfl d hb hc

theorem Base.survivor (p : Base A D u v) (hc : 5 ≤ credit ∅ (insert {u,v} D))
    (ha : a ∉ ({u,v} : Edge ℕ)) (he : ({u,a} : Edge ℕ) ∈ D) :
    ∃ f ∈ D, f ≠ {u,a} ∧ Loose (insert {v,a} D) f := by
  let B := insert ({u,v} : Edge ℕ) D
  have hva := touch (by simp : v ∈ ({u,v} : Edge ℕ)) ha
  have hh : ¬∀ w ∈ pts B \ {v,a}, ({v,w} : Edge ℕ) ∈ B ∧ ({a,w} : Edge ℕ) ∈ B :=
    fun h => (by have := rows_credit hva h;change 5 ≤ credit ∅ B at hc;omega)
  rw [not_forall] at hh
  obtain ⟨w,hw⟩ := hh
  rw [_root_.not_imp] at hw
  obtain ⟨⟨hw,hw'⟩,hn⟩ := And.intro (mem_sdiff.mp hw.1) hw.2
  have hwu : w ≠ u := by
    intro h
    subst w
    apply hn
    rw [pair_comm v u,pair_comm a u]
    exact ⟨mem_insert_self _ _,mem_insert_of_mem he⟩
  obtain ⟨f,hf,hf'⟩ := mem_pts.mp hw
  have h₀ : f ∈ D := (mem_insert.mp hf).resolve_left (by
    intro h;subst f;simp_all only [mem_insert,mem_singleton];tauto)
  refine ⟨f,h₀,?_,(outside_loose p.flat hw' hn hf hf').sub
    (insert_subset_insert _ (subset_insert _ _))⟩
  intro h;subst f;simp only [mem_insert,mem_singleton] at hf' hw';tauto

end Triadic.Fine
