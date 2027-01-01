import Triadic.Exposure

/-!
# Centred trials at a spine

The inverse failure probability below is stopped at the first success. Products
on distinct spines have exactly constant conditional expectation. The query
order can depend on every revealed answer.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {e : Edge V} {p : ℝ}

def odds (p : ℝ) (m : ℕ) := ((1-p)^m)⁻¹ - 1

theorem odds_nn (hp : 0 ≤ p) (hp' : p < 1) (m : ℕ) : 0 ≤ odds p m := by
  rw [odds,sub_nonneg,one_le_inv₀ (pow_pos (sub_pos.mpr hp') _)]
  exact pow_le_one₀ (sub_pos.mpr hp').le (by linarith)

theorem odds_mono (hp : 0 ≤ p) (hp' : p < 1) : Monotone (odds p) := by
  intro a b hab
  refine sub_le_sub ?_ le_rfl
  exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hp') _) (pow_pos (sub_pos.mpr hp') _)).mpr
    (pow_le_pow_of_le_one (sub_pos.mpr hp').le (by linarith) hab)

theorem odds_step (hp' : p < 1) (m : ℕ) :
    (1-p)*(-odds p (m+1)) + p*1 = -odds p m := by
  have : 1-p ≠ 0 := (sub_pos.mpr hp').ne'
  rw [odds,odds,pow_succ,mul_inv_rev]
  field_simp
  ring

def innovation (A : Palette) (p : ℝ) (S I : Cert V) (e : Edge V) :=
  if e ∈ graph A S then (1:ℝ) else -odds p (asked A I e).card

theorem innovation_initial (A : Palette) (p : ℝ) :
    innovation A p ∅ (coords V A) = (fun _ => 0) := by
  funext e
  simp [innovation,graph_start,asked,odds]

theorem asked_add (h : Observed A S I) (hi : i ∈ I) (e : Edge V) :
    asked A (I.erase i) e = if i.1 = e then insert i (asked A I e) else asked A I e := by
  have h' : coords V A \ I.erase i = insert i (coords V A \ I) := by
    ext j
    by_cases eq : j = i
    · subst j; simp [h.untested hi]
    · simp [eq]
  unfold asked
  rw [h',filter_insert]

theorem innovation_step (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i)
    (hp' : p < 1) :
    (1-p)*innovation A p S (I.erase i) i.1 +
      p*innovation A p (insert i S) (I.erase i) i.1 = innovation A p S I i.1 := by
  have hn : i ∉ asked A I i.1 := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hi
  unfold innovation
  rw [if_pos (fires he),if_neg he.2.1,if_neg he.2.1,asked_add h hi,if_pos rfl,
    card_insert_of_not_mem hn]
  exact odds_step hp' _

theorem innovation_fixed (h : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i)
    (p : ℝ) (hne : i.1 ≠ e) :
    innovation A p S (I.erase i) e = innovation A p S I e ∧
    innovation A p (insert i S) (I.erase i) e = innovation A p S I e := by
  simp [innovation,asked_add h hi,hne,h.increase hi he, Ne.symm hne]

/-- A single query preserves the conditional expectation of any square-free monomial. -/
theorem innovation_product (h : Observed A S I) (hi : i ∈ I)
    (he : eligible A (graph A S) i) (hp' : p < 1) (J : Graph V) :
    (1-p)*(∏ e ∈ J, innovation A p S (I.erase i) e) +
    p*(∏ e ∈ J, innovation A p (insert i S) (I.erase i) e) =
      ∏ e ∈ J, innovation A p S I e := by
  have H (B : Graph V) (hn : i.1 ∉ B) :
      (∏ e ∈ B, innovation A p S (I.erase i) e) = (∏ e ∈ B, innovation A p S I e) ∧
      (∏ e ∈ B, innovation A p (insert i S) (I.erase i) e) = ∏ e ∈ B, innovation A p S I e := by
    constructor
    · exact prod_congr rfl fun e he' =>
        (innovation_fixed h hi he p (fun hx => hn (hx.symm ▸ he'))).1
    · exact prod_congr rfl fun e he' =>
        (innovation_fixed h hi he p (fun hx => hn (hx.symm ▸ he'))).2
  by_cases hj : i.1 ∈ J
  · obtain ⟨h₀,h₁⟩ := H (J.erase i.1) (not_mem_erase _ _)
    rw [← mul_prod_erase _ _ hj,← mul_prod_erase J (innovation A p (insert i S) _) hj,
      ← mul_prod_erase J (innovation A p S I) hj,h₀,h₁,← mul_assoc,← mul_assoc,
      ← add_mul,innovation_step h hi he hp']
  obtain ⟨h₀,h₁⟩ := H J hj
  rw [h₀,h₁,← add_mul,sub_add_cancel,one_mul]

end Triadic
