import Triadic.Threshold

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {a u : ℝ} {p : ℕ → ℝ}

theorem probability_mono (V : Type) [Fintype V] (A : Palette) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    probability V A p ≤ probability V A q := by
  suffices future A (∅ : Cert V) q ≤ future A (∅ : Cert V) p by
    rw [future_empty,future_empty] at this
    linarith
  unfold future
  simp only [empty_union]
  apply avg_antitone hp hpq hq
  intro S T h
  by_cases hs : Propagates (V := V) A ↑S
  · have ht := hs.more (coe_subset.mpr h)
    simp only [flag_false (not_not.mpr hs),flag_false (not_not.mpr ht),le_refl]
  · exact (flag_le _).trans (flag_true hs).ge

def atRate (A : Palette) (p : ℕ → ℝ) (n : ℕ) := probability (Fin (n-A.k)) A (p n)

/-- Uniform version below the transition, for arbitrary sequences of rates. -/
theorem Sharp.below (h : Sharp A a) {b : ℝ} (hb : 0 < b) (hb' : b < a)
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ p n ∧ p n ≤ b/√n) :
    Tendsto (atRate A p) atTop (𝓝 0) := by
  apply tendsto_const_nhds.squeeze' (h.2.1 b hb hb')
  · filter_upwards [hr,eventually_small b one_pos] with n h1 h2
    exact (probability_bounds _ _ h1.1 (h1.2.trans h2)).1
  · filter_upwards [hr,eventually_small b one_pos] with n h1 h2
    exact probability_mono _ _ h1.1 h1.2 h2

theorem Sharp.above (h : Sharp A a) {b : ℝ} (hb : a < b)
    (hr : ∀ᶠ n : ℕ in atTop, b/√n ≤ p n ∧ p n ≤ 1) :
    Tendsto (atRate A p) atTop (𝓝 1) := by
  have hb0 := h.1.trans hb
  apply (h.2.2 b hb).squeeze' tendsto_const_nhds
  · filter_upwards [hr] with n h1
    exact probability_mono _ _ (by positivity) h1.1 h1.2
  · filter_upwards [hr] with n h1
    exact (probability_bounds _ _ (le_trans (by positivity) h1.1) h1.2).2

def quantile (A : Palette) (u : ℝ) (n : ℕ) :=
  sInf {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ u ≤ probability (Fin (n-A.k)) A p}

theorem Sharp.bracket (h : Sharp A a) (hu : 0 < u) (hu' : u < 1)
    {b d : ℝ} (hb : 0 < b) (hb' : b < a) (hd : a < d) :
    ∀ᶠ n : ℕ in atTop, b ≤ √n * quantile A u n ∧ √n * quantile A u n ≤ d := by
  have hd' := h.1.trans hd
  filter_upwards [(tendsto_order.mp (h.2.1 b hb hb')).2 u hu,
    (tendsto_order.mp (h.2.2 d hd)).1 u hu',eventually_small d one_pos,
    eventually_small b one_pos,eventually_gt_atTop (0:ℕ)] with n h₁ h₂ hd1 hb1 hn
  have hn' : 0 < √(n:ℝ) := by positivity
  let D := {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ u ≤ probability (Fin (n-A.k)) A p}
  have hmem : d/√n ∈ D := ⟨⟨by positivity,hd1⟩,h₂.le⟩
  have hbound : BddBelow D := ⟨0,fun _ hi => hi.1.1⟩
  rw [mul_comm,← div_le_iff₀ hn',← le_div_iff₀ hn']
  refine ⟨le_csInf (s := D) ⟨_,hmem⟩ ?_, csInf_le hbound hmem⟩
  intro p hp
  by_contra! hlt
  exact (not_le_of_gt h₁) (hp.2.trans (probability_mono _ _ hp.1.1 hlt.le hb1))

/-- Every fixed quantile, including the median, has leading coefficient a. -/
theorem Sharp.quantile_limit (h : Sharp A a) (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n : ℕ => √n * quantile A u n) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt h.1 hb)
    obtain ⟨hx₀,hxb⟩ := max_lt_iff.mp hx
    filter_upwards [h.bracket hu hu' hx₀ hx' (show a < a+1 by linarith)] with n hn
    exact hxb.trans_le hn.1
  · intro d hd
    obtain ⟨y,hy,hy'⟩ := exists_between hd
    obtain ⟨x,hx,hx'⟩ := exists_between h.1
    filter_upwards [h.bracket hu hu' hx hx' hy] with n hn
    exact hn.2.trans_lt hy'

end Triadic
