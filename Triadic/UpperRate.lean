import Triadic.Through

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {b R L D K η α ε u : ℝ}

theorem small_loss (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ loss η < ε := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1:ℝ)
  obtain ⟨n,hn,hn',hh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_order.mp h).2 _ one_pos).and ((tendsto_order.mp (loss_zero h)).2 _ hε))).exists
  exact ⟨_,by positivity,hn',hh⟩

theorem GapConstants.large_cap (h : GapConstants A b R L D) : 1 ≤ 4*D := by
  have hb := h.pos
  have hr := h.slope
  have hl := (show 0 ≤ 2*(A.k:ℝ) by positivity).trans h.limit
  linarith only [h.cap,show 0 ≤ 8*b*R*L by positivity]

theorem super_tail (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (hb : 16*b ≤ A.profile.critical)
    (ha : 0 < α) (ha' : α ≤ 1) (he : η < 1)
    (hcost : costFactor A (4*D)*α^(A.k+1) ≤ η) :
    ∀ᶠ n : ℕ in atTop, let c := upperC A (pace A α n)
      0 < c ∧ c/√n ≤ 1 ∧ 1 - chance A c n ≤ loss η + gapError b √n := by
  have hc := A.profile.critical_pos
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs := sqrt_to_top.comp ht
  filter_upwards [eventual_size h,eventually_advance A ha ha',eventually_ge_atTop A.k,
    hs.eventually (eventually_ge_atTop (2*A.profile.critical)),
    hs.eventually (eventually_ge_atTop (maxTree A (4*D))),
    (ht.atTop_mul_const hc).eventually (eventually_gt_atTop (16*(4*D)))]
    with n t a hn hp hr hx
  let V := Fin (n-A.k)
  let c := upperC A (pace A α n)
  have h₀ := hc.trans_le a.coeff.1
  have h₁ := a.pos.trans_le a.scale_le
  have h₂ : c/√n ≤ 1 := (div_le_one h₁).mpr (a.coeff.2.trans hp)
  have hv : (√n)^2 ≤ (Fintype.card V:ℝ)+A.k := by
    unfold V
    rw [Fintype.card_fin,Nat.cast_sub hn,sq_sqrt (by positivity)]
    linarith
  have hg : costFactor A (4*D)*(pace A α n * log n)^(A.k+1) ≤ η*√n := by
    rw [pace_power A _ a.positive a.log1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (sqrt_nonneg _)
  have hm : 16*b ≤ (c/√n)*√n := by rw [div_mul_cancel₀ _ h₁.ne'];exact hb.trans a.coeff.1
  refine ⟨h₀,h₂,?_⟩
  exact le_trans (a.upper_tail h.large_cap hx t.lower t.upper hv hr hp he hg)
    (add_le_add_left (gap_tail V hk h t.scale t.lower t.upper (div_pos h₀ h₁).le h₂ hm t.small) _)

theorem quantitative_supercritical (A : Palette) (hk : 2 ≤ A.k) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, let c := upperC A (pace A α n)
      0 < c ∧ c/√n ≤ 1 ∧ 1-ε < chance A c n := by
  obtain ⟨η,hη,hη',hl⟩ := small_loss (show 0 < ε/2 by positivity)
  have hc := A.profile.critical_pos
  obtain ⟨R,L,D,h⟩ := choose_gap A (show 0 < A.profile.critical/32 by positivity)
  let W := costFactor A (4*D)
  have hw : 1 ≤ W := costFactor_ge _ _
  have hw' := one_pos.trans_le hw
  let α := η/W
  have ha : 0 < α := div_pos hη hw'
  have ha' : α ≤ 1 := (div_le_one hw').mpr (hη'.le.trans hw)
  have hz : W*α^(A.k+1) ≤ η := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ha.le ha' (by omega)) hw'.le)
    exact (mul_div_cancel₀ _ hw'.ne').le
  refine ⟨α,ha,?_⟩
  filter_upwards [super_tail hk h (by linarith) ha ha' hη' hz,
    small_gapError h.pos (show 0 < ε/2 by positivity)] with n hh hg
  dsimp only at hh ⊢
  exact ⟨hh.1,hh.2.1,by linarith only [hh.2.2,hg,hl]⟩

theorem location_upper (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (hu' : u < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, √n * quantile A u n ≤
      A.profile.critical + J * log n / upperScale A n := by
  obtain ⟨α,ha,h⟩ := quantitative_supercritical A hk (sub_pos.mpr hu')
  have hc := A.profile.critical_pos
  refine ⟨4*A.profile.critical/α,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (A.k+2),eventually_gt_atTop (1:ℕ)] with n hh hn hn'
  dsimp only at hh
  rw [sub_sub_cancel] at hh
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn')
  have hs : 0 < √(n:ℝ) := by positivity
  have ht : 0 < upperScale A n := exp_pos _
  have eq : A.profile.critical+(4*A.profile.critical/α)*log n/upperScale A n =
      upperC A (pace A α n) := by
    unfold upperC pace
    field_simp
    ring
  obtain ⟨hp,he,_⟩ := quantile_solution A hn ⟨hu.le,hu'.le⟩
  rw [eq,mul_comm (√(n:ℝ)),← le_div_iff₀ hs]
  by_contra! hb
  have hg := probability_mono (Fin (n-A.k)) A (div_pos hh.1 hs).le hb.le hp.2
  rw [he] at hg
  exact not_le_of_gt hh.2.2 hg

end Triadic
