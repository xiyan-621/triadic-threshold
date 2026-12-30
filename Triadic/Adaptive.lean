import Triadic.Truncate
import Triadic.Affinity

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {M : ℕ} {p q E : ℝ}

theorem score_unit (A : Palette) (M : ℕ) (S I : Cert V) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    score A S I p (reached M) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨avg_nonneg I hp.1 hp.2 (fun _ => flag_nn _),?_⟩
  unfold score
  exact (avg_mono hp.1 hp.2 (g := fun _ => 1) fun _ => flag_le _).trans (avg_const _ _ _).le

theorem score_done (h : M ≤ (graph A S).card) (I : Cert V) (p : ℝ) :
    score A S I p (reached M) = 1 := by
  have ht : ∀ T : Cert V, reached M (graph A (S ∪ T)) = 1 := fun T =>
    flag_true (h.trans (card_le_card (graph_mono A subset_union_left)))
  simp only [score,ht,avg_const]

theorem step_paid (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (he₀ : 0 ≤ E) (he : (q-p)^2 ≤ 8*p^2*(1-q)*E) :
    1 ≤ √(1-p)*√(1-q) + √p*√q*exp E := by
  have hu : p ≤ √p*√q := by
    simpa only [← sq,sq_sqrt hp.le] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt hpq) (sqrt_nonneg p)
  have hh := affinity_upper hp.le hpq hq.le
  have hw : 1-affinity p q ≤ p*E := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*p*(1-q) by
      have := sub_pos.mpr hq;positivity)
    linarith only [hh,he]
  unfold affinity at hw
  linarith only [hw,mul_le_mul_of_nonneg_left (add_one_le_exp E) (hp.le.trans hu),
    mul_le_mul_of_nonneg_right hu he₀]

theorem decay_step {m n : ℕ} (hn : n+1 ≤ m)
    (he : 0 ≤ E) (h : 1 ≤ √(1-p)*√(1-q) + √p*√q*exp E) :
    exp (-(m:ℝ)*E) ≤ √(1-p)*√(1-q)*exp (-(m:ℝ)*E) +
      √p*√q*exp (-(n:ℝ)*E) := by
  have ht : exp E * exp (-(m:ℝ)*E) ≤ exp (-(n:ℝ)*E) := by
    have hn' : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hn' he]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-(m:ℝ)*E)).le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ √p*√q by positivity)]

/-- A success adds at least one edge. Failures do not spend any of the M-edge budget. -/
theorem adaptive_affinity (A : Palette) (M : ℕ) (S I : Cert V)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (he : 0 ≤ E) (hcost : (q-p)^2 ≤ 8*p^2*(1-q)*E) :
    exp (-((M-(graph A S).card:ℕ):ℝ)*E) ≤
      affinity (score A S I p (reached M)) (score A S I q (reached M)) := by
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,hpq.trans hq.le⟩
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le.trans hpq,hq.le⟩
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
  by_cases h : M ≤ (graph A S).card
  · rw [score_done h,score_done h,affinity_self ⟨zero_le_one,le_rfl⟩,
      Nat.sub_eq_zero_of_le h,Nat.cast_zero,neg_zero,zero_mul,exp_zero]
  by_cases hit : ∃ i ∈ I, eligible A (graph A S) i
  · obtain ⟨i,hi,hel⟩ := hit
    rw [score_split A S hi,score_split A S hi]
    have ih' := ih _ (erase_ssubset hi)
    have hh := graph_grows hel
    refine le_trans (decay_step (m := M-(graph A S).card)
      (n := M-(graph A (insert i S)).card) (by omega) he (step_paid hp hpq hq he hcost)) ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih' S) (by positivity))
      (mul_le_mul_of_nonneg_left (ih' (insert i S)) (by positivity))) ?_
    exact affinity_step hp' hq' (score_unit _ _ _ _ hp') (score_unit _ _ _ _ hp')
      (score_unit _ _ _ _ hq') (score_unit _ _ _ _ hq')
  rw [score_end hit,score_end hit,reached,affinity_self ⟨flag_nn _,flag_le _⟩,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) he

theorem truncated_affinity (V : Type) [Fintype V] (A : Palette) (M : ℕ)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1)
    (he : 0 ≤ E) (hcost : (q-p)^2 ≤ 8*p^2*(1-q)*E) :
    exp (-(M:ℝ)*E) ≤ affinity (truncated V A M p) (truncated V A M q) := by
  have h := adaptive_affinity A M ∅ (coords V A) hp hpq hq he hcost
  rw [score_empty,score_empty] at h
  apply le_trans _ h
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr (Nat.sub_le _ _))) he

end Triadic
