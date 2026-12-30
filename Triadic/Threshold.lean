import Triadic.Reserve

/-! The propagation threshold in the finite independent product model. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {c : ℝ}

theorem reserve_from_empty {V : Type} [Fintype V] {S : Cert V} {n r h ε s : ℝ}
    (R : Ready A n h ε) (hn' : (Fintype.card V:ℝ) ≤ n)
    (hr : Large A r) (hc : Core A n r S) (hl : (2/r+5*h)/√n ≤ s) (hs : s ≤ 1) :
    future A (∅ ∪ S) s ≤ 2/r+5*ε := by
  rw [empty_union]
  exact reserve R hn' hr hc hl hs

theorem supercritical_error (hk : 2 ≤ A.k) (hc : A.profile.critical < c)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n in atTop, 1 - chance A c n ≤ 7*ε := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hb' := A.profile.critical_pos.trans hb
  let h := (c-b)/10
  have hh : 0 < h := by unfold h;linarith
  obtain ⟨r,hr,hr'⟩ := choose_large A (lt_min he hh)
  have hr0 : 0 < r := by linarith [hr.1]
  have hc' : b+(2/r+5*h) ≤ c := by
    have h' := (le_min_iff.mp hr').2
    unfold h at *
    linarith
  filter_upwards [initial_core hb hr.1 he he',eventually_ready hk hh he,
    eventually_small c one_pos] with n hi R hs
  let V := Fin (n-A.k)
  have hv : Fintype.card V = n-A.k := Fintype.card_fin _
  have hv' : (Fintype.card V:ℝ) ≤ n := by
    rw [hv]
    exact_mod_cast Nat.sub_le n A.k
  have hcst : b/√n + (2/r+5*h)/√n ≤ c/√n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hc' (sqrt_nonneg _)
  have ht : (2/r+5*h)/√n ≤ 1 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ b/√n)).trans (hcst.trans hs)
  unfold chance
  rw [← future_empty]
  refine le_trans (future_step (Core A n r) (by positivity) (by positivity)
    hcst hs (β := 2/r+5*ε) (by positivity) (hi V hv) ?_) ?_
  · intro T ht'
    exact reserve_from_empty R hv' hr ht' le_rfl ht
  · linarith [(le_min_iff.mp hr').1]

/-- The supercritical half, with all layers coupled to the original product law. -/
theorem supercritical_one (A : Palette) (hk : 2 ≤ A.k) {c : ℝ}
    (hc : A.profile.critical < c) : Tendsto (chance A c) atTop (𝓝 1) := by
  have hc' := A.profile.critical_pos.trans hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : 0 < min ((1-a)/8) 1 := lt_min (by linarith) one_pos
    filter_upwards [supercritical_error hk hc he (min_le_right _ _)] with n hn
    linarith [min_le_left ((1-a)/8) (1:ℝ)]
  · intro a ha
    filter_upwards [eventually_small c one_pos] with n hn
    exact lt_of_le_of_lt (probability_bounds _ _ (by positivity) hn).2 ha

/-- A positive leading constant, specified by its two one-sided limits. -/
def Sharp (A : Palette) (a : ℝ) : Prop :=
  0 < a ∧ (∀ c : ℝ, 0 < c → c < a → Tendsto (chance A c) atTop (𝓝 0)) ∧
    ∀ c : ℝ, a < c → Tendsto (chance A c) atTop (𝓝 1)

theorem sharp_threshold (A : Palette) (hk : 2 ≤ A.k) : Sharp A A.profile.critical :=
  ⟨A.profile.critical_pos, fun _ => subcritical_zero A, fun _ => supercritical_one A hk⟩

theorem Sharp.unique {a b : ℝ} (ha : Sharp A a) (hb : Sharp A b) : a = b := by
  have aux : ∀ {x y : ℝ}, Sharp A x → Sharp A y → ¬ x < y := by
    intro x y hx hy h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    exact one_ne_zero (tendsto_nhds_unique (hx.2.2 c hc) (hy.2.1 c (hx.1.trans hc) hc'))
  exact le_antisymm (le_of_not_gt (aux hb ha)) (le_of_not_gt (aux ha hb))

end Triadic
