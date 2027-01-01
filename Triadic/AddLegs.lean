import Triadic.Credit

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names
variable {s : Tower} {A R g : SetOf} {B : Edges} {u v a : ℕ} {k : ℕ}
  {K : Kernel s} {m : Ink s}

theorem Class.spokes (h : Class R B k) (hg : g ∈ parts u v) (ha : a ∉ pts B)
    (har : a ∉ R) (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) (hr : u ∉ R ∨ v ∉ R) :
    Class R (B ∪ Names.spokes g a) k :=
  (h.push ha har huv hua hva hr).sub (union_subset_union Subset.rfl (spokes_sub hg a))

theorem write_spokes (ha : a ∉ pts B) (hga : a ∉ g) (i : ℕ) (x : Map (s.V i)) :
    word (B ∪ spokes g a) (writeOn m (spokes g a) K i) x =
      word B (m i) x * leg g (K i) x (x a) := by
  have hd : Disjoint B (spokes g a) := by
    refine disjoint_left.mpr fun e he h => ?_
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact ha (right_pt he)
  rw [write_value hd,word_spokes hga]

theorem spokes_inside (hg : g ∈ parts u v) (hu : u ∈ A) (hv : v ∈ A) (a : ℕ) :
    pts (spokes g a) ⊆ insert a A :=
  (pts_mono (spokes_sub hg a)).trans <|
    page_in (mem_insert_of_mem hu) (mem_insert_of_mem hv) (mem_insert_self _ _)

theorem spokes_missing (he : ({u,v} : Edge ℕ) ∉ B) (hua : u ≠ a) (hva : v ≠ a)
    (hg : g ∈ parts u v) : ({u,v} : Edge ℕ) ∉ B ∪ spokes g a :=
  fun hx => stays_missing he hua hva (union_subset_union Subset.rfl (spokes_sub hg a) hx)

namespace Cut
variable {l : Cut s} {J j : ℕ → ℕ} {U : Edges}

abbrev Mixed (l : Cut s) (J : ℕ → ℕ) (B : Edges) (m : Ink s) := l.Coloured J B B m

theorem Coloured.mixed (h : l.Coloured J B U m) : l.Mixed J B m :=
  fun e he => (h e he).imp_right fun hh => ⟨he,hh.2⟩

theorem Coloured.spokes (h : l.Coloured J B U m) (hs : Sound B)
    (he : ({u,v} : Edge ℕ) ∉ B) (hua : u ≠ a) (hva : v ≠ a) (ha : a ∉ pts B)
    (hg : g ∈ parts u v) (hj : l.Below j J) :
    l.Mixed J (B ∪ Names.spokes g a)
      (writeOn m (Names.spokes g a) (fun i => s.X i (j i))) := by
  have hd : B ∪ Names.spokes g a ⊆ B ∪ page u v a :=
    union_subset_union Subset.rfl (spokes_sub hg a)
  intro f hf
  by_cases ht : f ∈ Names.spokes g a
  · right
    have hl : Loose (B ∪ page u v a) f := by
      have hh := spokes_sub hg a ht
      simp [page] at hh
      rcases hh with rfl|rfl
      · exact loose_new_left hs ha hua hva he
      rw [page_symm]
      exact loose_new_left hs ha hva hua (by rw [pair_comm];exact he)
    exact ⟨hf,hl.sub hd,j,hj,Eventually.of_forall fun _ => if_pos ht⟩
  have hb := (mem_union.mp hf).resolve_right ht
  have hw (i : ℕ) : writeOn m (Names.spokes g a) (fun i => s.X i (j i)) i f = m i f :=
    if_neg ht
  rcases h f hb with ⟨k,hk,hf⟩|⟨_,hl,k,hk,hf'⟩
  · exact .inl ⟨k,hk,hf.mono fun i hi => (hw i).trans hi⟩
  exact .inr ⟨hf,(hl.push hb hs (ne_of_mem_of_not_mem hb he) ha).sub hd,
    k,hk,hf'.mono fun i hi => (hw i).trans hi⟩

end Cut
end Triadic.Fine
