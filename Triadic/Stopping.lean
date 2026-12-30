import Triadic.Comparison

/-! Equivalence to completeness at a deterministic finite stopping time. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {ω : Set (Trial V)}

theorem round_closed {i : ℕ} (h : round A ω (i+1) ⊆ round A ω i)
    (t : ℕ) : round A ω t ⊆ round A ω i := by
  induction t with
  | zero => exact Set.empty_subset _
  | succ t ih =>
    rintro e ⟨r,hr,he,hp⟩
    exact h ⟨r,hr,he,fun g hg => ih (hp g hg)⟩

theorem finite_stopping [Fintype V] : Propagates A ω ↔
    ∀ e : Edge V, e.card = 2 → e ∈ round A ω ((Fintype.card V).choose 2) := by
  rw [propagates_iff]
  refine ⟨?_,fun h e he => ⟨_,h e he⟩⟩
  intro h e he
  let R := round A ω
  let F := fun i => (allPairs V).filter fun f => f ∈ R i
  let N := (allPairs V).card
  have hN : (Fintype.card V).choose 2 = N := by simp [N,allPairs]
  rw [hN]
  by_contra hmiss
  obtain ⟨t,ht⟩ := h e he
  have key : ∀ i ≤ N, i ≤ (F i).card := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have grow : ¬ R (i+1) ⊆ R i :=
        fun heq => hmiss (round_mono _ _ (by omega : i ≤ N) (round_closed heq t ht))
      have strict : F i ⊂ F (i+1) := by
        constructor
        · intro f hf
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
          exact mem_filter.mpr ⟨h₁,round_mono _ _ (Nat.le_succ _) h₂⟩
        · intro hsub
          apply grow
          intro f hf
          have card : f.card = 2 := by
            obtain ⟨_,hl,_,_⟩ := hf
            exact hl.1
          exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_allPairs.mpr card,hf⟩))).2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card strict))
  have hlt : F N ⊂ allPairs V :=
    ⟨filter_subset _ _,fun hs => hmiss (mem_filter.mp (hs (mem_allPairs.mpr he))).2⟩
  exact (not_lt_of_ge (key N le_rfl)) (card_lt_card hlt)

theorem completes_at [Fintype V] {k : ℕ} (hk : 1 ≤ k) (S : Finset (Book V k)) :
    completes S ↔ ∀ e : Edge V, e.card = 2 →
      e ∈ (stages S ((Fintype.card V).choose 2)).2 := by
  rw [completes_iff hk,finite_stopping,stages_eq hk]

end Triadic
