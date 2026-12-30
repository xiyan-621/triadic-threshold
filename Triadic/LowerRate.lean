import Triadic.Discount

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {n : ℕ} {t u : ℝ}

theorem lowerC_range (a : Timing A n t) (hd : penalty A < t) :
    0 < lowerC A t ∧ lowerC A t ≤ A.profile.critical ∧
    A.profile.critical - A.profile.critical*(penalty A+1)/t ≤ lowerC A t := by
  have hp := a.pos
  have hc := A.profile.critical_pos
  have hq : 1-1/t ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨h₁,h₂⟩ := discount_mem hp hd
  refine ⟨mul_pos (mul_pos hc h₁) a.q_pos,?_,?_⟩
  · have h := mul_le_mul h₂ hq a.q_pos.le one_pos.le
    rw [one_mul] at h
    unfold lowerC
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hc.le).trans (by rw [mul_one])
  · unfold lowerC discount
    field_simp
    rw [div_le_div_iff₀ hp (mul_pos hp hp)]
    linarith only [mul_pos (mul_pos hc (penalty_pos A)) hp]

theorem lower_error (a : Timing A n t) (hd : penalty A < t) (hr : 1+A.profile.root ≤ t)
    (hn : A.k+2 ≤ n) (hp : A.profile.critical ≤ √n) :
    chance A (lowerC A t) n ≤ 2*A.profile.root/t := by
  let b := A.profile.critical * discount A t
  let z := A.profile.root * discount A t
  let c := lowerC A t
  have ht := a.pos
  have hs := ht.trans_le a.scale_le
  have hdc := discount_mem ht hd
  have hb : 0 < b := mul_pos A.profile.critical_pos hdc.1
  have hc : 0 < c := (lowerC_range a hd).1
  have he : c/b = 1-1/t := mul_div_cancel_left₀ _ hb.ne'
  have hcb : c < b := (div_lt_one hb).mp (by rw [he];linarith [one_div_pos.mpr ht])
  have hp₁ : c/√n ≤ 1 := (div_le_one hs).mpr ((lowerC_range a hd).2.1.trans hp)
  have hp₀ : 0 ≤ c/√n := by positivity
  have hcut : (n:ℝ)^2*(c/b)^batch n t ≤ 1 := by rw [he];exact a.small_discount
  let x : Fin (n-A.k) := ⟨0,by omega⟩
  let y : Fin (n-A.k) := ⟨1,by omega⟩
  have hxy : x ≠ y := by intro e;have := congrArg Fin.val e;simp [x,y] at this
  refine le_trans (finite_lower (A := A) _ ({x,y} : Edge _) (card_pair hxy) hc.le hcb
    (a.linear_limits hd hr) hcut (mass_nonneg hp₀ hp₁ _) (bernoulli_cylinders hp₀ hp₁)
    (by simp) (fun _ hi => (mem_filter.mp hi).2)) ?_
  rw [he,sub_sub_cancel,one_div_one_div]
  have h := mul_le_mul_of_nonneg_left hdc.2 A.profile.root_pos.le
  rw [mul_one] at h
  rw [le_div_iff₀ ht]
  field_simp
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
    mul_le_mul_of_nonneg_left a.quadratic A.profile.root_pos.le]

theorem quantitative_subcritical (A : Palette) :
    Tendsto (fun n => chance A (lowerC A (precision A n)) n) atTop (𝓝 0) := by
  have h := (precision_grows A).const_div_atTop (2*A.profile.root)
  have h₁ := (precision_grows A).eventually (eventually_gt_atTop (penalty A))
  have h₂ := (precision_grows A).eventually (eventually_ge_atTop (1+A.profile.root))
  have h₃ := (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop A.profile.critical)
  apply tendsto_const_nhds.squeeze' h
  · filter_upwards [eventual_timing A,h₁,h₃] with n a hd hc
    have hr := lowerC_range a hd
    exact (probability_bounds _ _ (div_nonneg hr.1.le (sqrt_nonneg _))
      ((div_le_one (a.pos.trans_le a.scale_le)).mpr (hr.2.1.trans hc))).1
  filter_upwards [eventual_timing A,h₁,h₂,h₃,eventually_ge_atTop (A.k+2)] with n a hd hr hp hn
  exact lower_error a hd hr hn hp

theorem location_lower (A : Palette) (hu : 0 < u) (hu' : u < 1) :
    ∀ᶠ n : ℕ in atTop, A.profile.critical - A.profile.critical*(penalty A+1)/precision A n ≤
      √n * quantile A u n := by
  filter_upwards [eventual_timing A,(precision_grows A).eventually (eventually_gt_atTop (penalty A)),
    (tendsto_order.mp (quantitative_subcritical A)).2 _ hu,eventually_ge_atTop (A.k+2),
    eventually_small A.profile.critical one_pos] with n a hd hh hn hp
  obtain ⟨hp₀,he,_⟩ := quantile_solution A hn ⟨hu.le,hu'.le⟩
  obtain ⟨_,hs,hl⟩ := lowerC_range a hd
  apply hl.trans
  rw [mul_comm,← div_le_iff₀ (a.pos.trans_le a.scale_le)]
  by_contra! h
  have hb := probability_mono (Fin (n-A.k)) A hp₀.1 h.le
    ((div_le_div_of_nonneg_right hs (sqrt_nonneg _)).trans hp)
  rw [he] at hb
  exact not_le_of_gt hh hb

end Triadic
