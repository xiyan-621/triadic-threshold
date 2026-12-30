import Triadic.Books

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {p q s β δ : ℝ} {S T : Cert V}

omit [Fintype V] in
theorem Propagates.more {ω ω' : Set (Trial V)}
    (h : Propagates A ω) (hst : ω ⊆ ω') : Propagates A ω' := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun e he => hst (hd e he)⟩

/-- Failure probability after adding one independent product sample at rate p. -/
def future (A : Palette) (S : Cert V) (p : ℝ) : ℝ :=
  avg (coords V A) p (fun T => flag (¬ Propagates (V := V) A ↑(S ∪ T)))

theorem future_empty (V : Type) [Fintype V] (A : Palette) (p : ℝ) :
    future A (∅ : Cert V) p = 1 - probability V A p := by
  unfold future probability
  simp only [empty_union]
  rw [avg_not_flag,avg_flag]

theorem future_done (h : Propagates (V := V) A ↑S) (p : ℝ) : future A S p = 0 := by
  have e : (fun T : Cert V => flag (¬ Propagates (V := V) A ↑(S ∪ T))) = (fun _ => 0) := by
    funext T
    exact flag_false (not_not.mpr (h.more (coe_subset.mpr subset_union_left)))
  rw [future,e,avg_const]

theorem future_le_one (A : Palette) (S : Cert V) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    future A S p ≤ 1 := by
  unfold future
  refine le_trans (avg_mono hp hp' ?_) (avg_const _ _ 1).le
  exact fun _ => flag_le _

/-- Separate one fresh layer. The successful samples can determine the next
state before the remaining independent sample is taken. -/
theorem future_step (Good : Cert V → Prop) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcost : p+q ≤ s) (hs : s ≤ 1) (hβ : 0 ≤ β)
    (hbad : avg (coords V A) p (fun T => flag (¬ Good T)) ≤ δ)
    (hgood : ∀ T, Good T → future A (S ∪ T) q ≤ β) :
    future A S s ≤ δ + β := by
  let f := fun U : Cert V => flag (¬ Propagates (V := V) A ↑(S ∪ U))
  have hm : Antitone f := by
    intro U W huw
    by_cases h : Propagates (V := V) A ↑(S ∪ U)
    · have h' : Propagates (V := V) A ↑(S ∪ W) :=
        h.more (coe_subset.mpr (union_subset_union (Subset.refl _) huw))
      simp only [f,flag_false (not_not.mpr h),flag_false (not_not.mpr h'),le_refl]
    · exact (flag_le _).trans (flag_true h).ge
  have hh : p ≤ 1 := by linarith
  calc
    _ ≤ avg (coords V A) p (fun T => avg (coords V A) q (fun W => f (T ∪ W))) :=
      sprinkle hp hq hcost hs f hm
    _ ≤ avg (coords V A) p (fun T => flag (¬Good T) + β) := by
      refine avg_mono hp hh fun T => ?_
      have e : avg (coords V A) q (fun W => f (T ∪ W)) = future A (S ∪ T) q := by
        simp only [f,future,union_assoc]
      rw [e]
      by_cases ht : Good T
      · rw [flag_false (not_not.mpr ht),zero_add]
        exact hgood T ht
      · rw [flag_true ht]
        exact (future_le_one _ _ hq (by linarith)).trans (le_add_of_nonneg_right hβ)
    _ ≤ _ := by rw [avg_add,avg_const]; exact add_le_add hbad le_rfl

end Triadic
