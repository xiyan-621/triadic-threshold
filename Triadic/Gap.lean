import Triadic.Dense

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S : Cert V}
  {G : Graph V} {p s b R L D : ℝ} {Y : Finset V}

theorem edges_le_sum (hg : Sound G) : (G.card:ℝ) ≤ ∑ x, ((row G x).card:ℝ) := by
  let T := fun x => (row G x).image fun y => ({x,y} : Edge V)
  have h : G ⊆ univ.biUnion T := by
    intro e he
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (hg e he)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,mem_row.mpr he,rfl⟩⟩
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card h).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le)))

theorem sum_degrees_cap {d : ℝ} (h : ∀ x ∈ Y, ((row G x).card:ℝ) ≤ d) :
    ∑ x ∈ Y, ((row G x).card:ℝ) ≤ Y.card*d := by
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul Y _ _ h

theorem GapConstants.cap_pos (h : GapConstants A b R L D) : 0 < D := by
  have hb := h.pos
  have hr := h.slope
  have hl := (show 0 ≤ 2*(A.k:ℝ) by positivity).trans h.limit
  exact lt_of_lt_of_le (by positivity) h.cap

theorem few_high (hs : 0 < s) (hd : 0 < D) (hn : (Fintype.card V:ℝ) ≤ s^2)
    (hl : ∀ x ∈ (high s G)ᶜ, ((row G x).card:ℝ) ≤ D*s)
    (hm : ((high s G).card:ℝ) ≤ s^2/3) :
    ((high s G).card:ℝ) ≤ 3*D*s := by
  let H := high s G
  have h₁ : s^2/3*H.card ≤ crossCount G H Hᶜ := by
    apply cross_floor
    intro x hx
    have h := mem_high.mp hx
    have aux := (card_le_card_sdiff_add_card (s := row G x) (t := H))
    rw [sdiff_eq_inter_compl] at aux
    have hv : ((row G x).card:ℝ) ≤ ((row G x ∩ Hᶜ).card:ℝ) + H.card := by exact_mod_cast aux
    change (H.card:ℝ) ≤ _ at hm
    linarith
  rw [cross_comm] at h₁
  have h₂ : crossCount G Hᶜ H ≤ s^2*(D*s) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_univ Hᶜ)).trans hn) (show 0 ≤ D*s by positivity))
    refine le_trans (sum_le_sum fun x _ =>
      Nat.cast_le.mpr (card_le_card (inter_subset_left (s₁ := row G x) (s₂ := H)))) ?_
    exact sum_degrees_cap hl
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  change s^2*(H.card:ℝ) ≤ _
  linarith only [h₁,h₂]

theorem gap_deterministic (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (t : GapScale A b L D s) (hn : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 16*b ≤ p*s) (hc : Controlled A p s (graph A S))
    (he : Expands b s (graph A S)) :
    graph A S = allPairs V ∨ ((graph A S).card:ℝ) ≤ 4*D*s^3 := by
  let G := graph A S
  let H := high s G
  have hs := lt_of_lt_of_le one_pos t.one
  by_cases hm : s^2/3 ≤ (H.card:ℝ)
  · exact Or.inl (large_high_complete hk h t hn hp hc he hm)
  right
  have hl : ∀ x ∈ Hᶜ, ((row G x).card:ℝ) ≤ D*s :=
    fun _ hx => low_degree hk h t hn hp hc he (mem_compl.mp hx)
  have hh : ∀ x ∈ H, ((row G x).card:ℝ) ≤ s^2 :=
    fun x _ => (Nat.cast_le.mpr (card_le_univ (row G x))).trans hn
  have hd := h.cap_pos
  have hu : (H.card:ℝ) ≤ 3*D*s := few_high hs hd hn hl (le_of_not_ge hm)
  apply le_trans (edges_le_sum (graph_sound A S))
  rw [← sum_add_sum_compl H]
  refine (add_le_add (sum_degrees_cap hh) (sum_degrees_cap hl)).trans ?_
  have hw := (Nat.cast_le.mpr (card_le_univ Hᶜ)).trans hn
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ D*s by positivity)]

end Triadic
