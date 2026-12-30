import Triadic.TreeMass

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {b y : ℝ}

/-- A finite family of forests of prescribed depth budgets. The right-hand
side is the sum of individual success probabilities, not a union probability. -/
theorem forest_family (A : Palette) (hb : 0 < b) (hy : 0 < y)
    (B : Finset V) (G : Graph V) (d : Edge V → ℕ) (hs : Sound G) (hv : pts G ⊆ B)
    (hn : y^2 + A.k + B.card + (fuel A G d : ℝ) ≤ Fintype.card V) :
    ∃ F : Finset (Cert V),
      (∀ R ∈ F, Forest A B G R ∧ R.card ≤ fuel A G d) ∧
      demand A b y G d ≤ ∑ R ∈ F, (b/y)^R.card := by
  suffices aux : ∀ m : ℕ, fuel A G d ≤ m →
      ∃ F : Finset (Cert V),
        (∀ R ∈ F, Forest A B G R ∧ R.card ≤ fuel A G d) ∧
        demand A b y G d ≤ ∑ R ∈ F, (b/y)^R.card from aux _ le_rfl
  intro m
  induction m using Nat.strong_induction_on generalizing B G d with
  | h m ih =>
    intro hm
    rcases G.eq_empty_or_nonempty with hG|⟨e,he⟩
    · subst G
      exact ⟨{∅},by simp [forest_empty],by simp [demand]⟩
    let I := options A (univ \ B) (d e)
    let g := fun r : Choice V => nextG G e r.1
    let d' := fork G e d
    have hexp : ∀ r ∈ I, Expansion A B G e r :=
      fun r hr => option_expansion he hs hv hr
    have hdec : ∀ r ∈ I, fuel A (g r) d' + r.1.card + 1 ≤ fuel A G d :=
      fun r hr => (hexp r hr).decrease (option_zero hr)
    have hrec : ∀ r ∈ I, ∃ F : Finset (Cert V),
        (∀ R ∈ F, Forest A (B ∪ r.1) (g r) R ∧ R.card ≤ fuel A (g r) d') ∧
        demand A b y (g r) d' ≤ ∑ R ∈ F, (b/y)^R.card := by
      intro r hr
      have H := hexp r hr
      have L := hdec r hr
      refine ih (fuel A (g r) d') (by omega) _ _ _ (H.next_sound hs) H.next_pts ?_ le_rfl
      rw [card_union_of_disjoint H.fresh, Nat.cast_add]
      have h' : (fuel A (g r) d' : ℝ) + r.1.card + 1 ≤ fuel A G d := by exact_mod_cast L
      change y^2 + (A.k:ℝ) + (B.card+r.1.card : ℝ) + (fuel A (g r) d':ℝ) ≤ _
      linarith
    choose! F hgood hsum using hrec
    let add := fun (r : Choice V) (T : Cert V) => insert (e,r) T
    let branch := fun r => (F r).image (add r)
    have dis : (↑I : Set (Choice V)).PairwiseDisjoint branch := by
      intro r hr s hs' hne
      apply disjoint_left.mpr
      intro T hT hT'
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hT
      obtain ⟨W,hw,eq⟩ := mem_image.mp hT'
      have mem : (e,r) ∈ add s W := eq.symm ▸ mem_insert_self _ _
      rcases mem_insert.mp mem with a|a
      · exact hne (Prod.mk.inj a).2
      exact (hexp s hs').prior (hgood s hs' W hw).1 (mem_image.mpr ⟨_,a,rfl⟩)
    refine ⟨I.biUnion branch, ?_, ?_⟩
    · intro R hR
      obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hR
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨ft,hc⟩ := hgood r hr T ht
      exact ⟨(hexp r hr).graft ft,(card_insert_le _ _).trans (by have := hdec r hr; omega)⟩
    · have hZ : y^2 + A.k ≤ ((univ \ B).card:ℝ) := by
        have h : (((univ \ B).card : ℝ) + B.card) = Fintype.card V := by
          exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ B)).trans card_univ
        linarith [Nat.cast_nonneg (α := ℝ) (fuel A G d)]
      rw [sum_biUnion dis]
      apply le_trans (demand_step (d := d) he hs hv hb hy hZ)
      apply sum_le_sum
      intro r hr
      apply le_trans (mul_le_mul_of_nonneg_left (hsum r hr) (by positivity : 0 ≤ b/y))
      have ht : ∀ U ∈ F r, (e,r) ∉ U :=
        fun U h => (hexp r hr).fresh_not_mem (hgood r hr U h).1
      have hinj : Set.InjOn (add r) (↑(F r)) := by
        intro U hu W hw eq
        have t := congrArg (fun R : Cert V => R.erase (e,r)) eq
        simpa only [add,erase_insert (ht U hu),erase_insert (ht W hw)] using t
      unfold branch
      rw [sum_image hinj, mul_sum]
      exact le_of_eq (sum_congr rfl fun U hu => by
        rw [show add r U = insert (e,r) U from rfl,card_insert_of_not_mem (ht U hu),pow_succ'])
end Triadic
