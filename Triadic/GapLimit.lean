import Triadic.Truncate

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {b R L D ε : ℝ}

theorem choose_gap (A : Palette) (hb : 0 < b) :
    ∃ R L D, GapConstants A b R L D := by
  let R := 1/b^2
  let L := max (2*(A.k:ℝ)) (4*R*A.k.factorial)
  exact ⟨R,L,8*b*R*L+1,hb,by unfold R;positivity,
    by unfold R;rw [mul_one_div,div_self (by positivity)],le_max_left _ _,le_max_right _ _,le_rfl⟩

theorem eventual_scale (h : GapConstants A b R L D) :
    ∀ᶠ s : ℝ in atTop, GapScale A b L D s := by
  have ht : Tendsto (fun s => b*s) atTop atTop := tendsto_id.const_mul_atTop h.pos
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (6*(A.k:ℝ)),
    ht.eventually (eventually_gt_atTop (10*(A.k.factorial:ℝ))),
    ht.eventually (eventually_ge_atTop 2),ht.eventually (eventually_ge_atTop (2*L)),
    eventually_ge_atTop (12*D),eventually_gt_atTop (D+1)] with s a c d e f g i
  exact ⟨a,c,d,e,f,g,i⟩

structure Sized (A : Palette) (b L D : ℝ) (n : ℕ) : Prop where
  scale : GapScale A b L D √n
  lower : 11*(√n)^2/12 ≤ (Fintype.card (Fin (n-A.k)):ℝ)
  upper : (Fintype.card (Fin (n-A.k)):ℝ) ≤ (√n)^2
  small : (√n)^2*exp (-(b*√n)) ≤ 1

theorem eventual_size (h : GapConstants A b R L D) :
    ∀ᶠ n : ℕ in atTop, Sized A b L D n := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(sqrt_to_top.comp ht).eventually (eventual_scale h),
    ht.eventually (polyexp_small h.pos one_pos),eventually_ge_atTop A.k,
    ht.eventually (eventually_ge_atTop (12*(A.k:ℝ))),ht.eventually (eventually_ge_atTop 1)]
    with n t h₁ hn h₂ h₃
  refine ⟨t,?_,?_,?_⟩
  · rw [Fintype.card_fin,Nat.cast_sub hn,sq_sqrt (by positivity)]
    linarith
  · rw [Fintype.card_fin,Nat.cast_sub hn,sq_sqrt (by positivity)]
    exact sub_le_self _ (Nat.cast_nonneg _)
  · rw [sq_sqrt (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2)
      (exp_pos _).le) h₁

theorem small_gapError (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, gapError b √n ≤ ε := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he' : 0 < ε/2 := by positivity
  filter_upwards [ht.eventually (polyexp_small hb he'),ht.eventually (polyexp_small one_pos he'),
    ht.eventually (eventually_ge_atTop 1)] with n h₁ h₂ hn
  rw [one_mul] at h₂
  rw [gapError,sq_sqrt (by positivity)]
  have ha := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    (exp_pos (-√(n:ℝ))).le
  linarith only [h₁,h₂,ha]

/-- Uniform dichotomy throughout and above the critical regime, with an explicit tail. -/
theorem sparse_or_complete (A : Palette) (hk : 2 ≤ A.k) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 16*b ≤ p*√n →
      let V := Fin (n-A.k)
      avg (coords V A) p (fun T => flag (graph A T ≠ allPairs V ∧
        K*(√n)^3 < ((graph A T).card:ℝ))) ≤ gapError b √n := by
  obtain ⟨R,L,D,h⟩ := choose_gap A hb
  refine ⟨4*D,by have := h.cap_pos; positivity,?_⟩
  filter_upwards [eventual_size h] with n t
  exact fun p hp hp' hr => gap_tail _ hk h t.scale t.lower t.upper hp hp' hr t.small

end Triadic
