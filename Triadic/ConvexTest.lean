import Triadic.Corners

/-!
# Power tests for multiaffine sums

Dyadic powers suffice for high moments and use only the elementary
variance inequality for a finite probability vector.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {E J B : Type} [Fintype E] [Fintype J] [Nonempty J] {l h : ℝ}

theorem test_square (hl : 0 < l) (hh : 0 < h) {X : E → J → ℝ}
    (hx : ∀ i j, X i j ∈ Set.Icc (-l) h) (F : (E → J → ℝ) → ℝ) :
    (test l h F X)^2 ≤ test l h (fun x => (F x)^2) X := by
  let t := test l h F X
  let G := fun a : E → Atom J => F (fun i => val l h (a i))
  have hn : 0 ≤ ∑ a, (prob l h X a * (G a)^2 -
      2*t*(prob l h X a * G a) + t^2 * prob l h X a) := by
    refine sum_nonneg fun a _ => ?_
    linarith only [mul_nonneg (prob_nonneg hl hh hx a) (sq_nonneg (G a-t))]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,prob_sum hl hh] at hn
  change 0 ≤ test l h (fun x => (F x)^2) X - 2*t*t + t^2 * 1 at hn
  change t^2 ≤ _
  linarith only [hn]

theorem test_power (hl : 0 < l) (hh : 0 < h) {X : E → J → ℝ}
    (hx : ∀ i j, X i j ∈ Set.Icc (-l) h) (F : (E → J → ℝ) → ℝ) (k : ℕ) :
    (test l h F X)^(2^k) ≤ test l h (fun x => (F x)^(2^k)) X := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using test_square hl hh hx F
    | succ k =>
      simp only [pow_succ (2:ℕ) (k+1),pow_mul]
      have hnn : 0 ≤ test l h F X ^ (2^(k+1)) := by rw [pow_succ,pow_mul]; exact sq_nonneg _
      exact (pow_le_pow_left₀ hnn ih 2).trans (test_square hl hh hx _)

omit [Nonempty J] in
theorem test_sum (l h : ℝ) (X : E → J → ℝ) (U : Finset B)
    (f : B → (E → J → ℝ) → ℝ) :
    test l h (fun x => ∑ b ∈ U, f b x) X = ∑ b ∈ U, test l h (f b) X := by
  unfold test
  simp only [mul_sum]
  exact sum_comm

omit [Nonempty J] in
theorem test_product (l h : ℝ) (X : E → J → ℝ) (f : E → (J → ℝ) → ℝ) :
    test l h (fun x => ∏ i, f i (x i)) X =
      ∏ i, ∑ a : Atom J, wt l h (X i) a * f i (val l h a) := by
  rw [Fintype.prod_sum (κ := fun _ : E => Atom J)]
  exact sum_congr rfl fun a _ => (prod_mul_distrib).symm

theorem test_subset (hl : 0 < l) (hh : 0 < h) (X : E → J → ℝ)
    (U : Finset E) (f : E → (J → ℝ) → ℝ) :
    test l h (fun x => ∏ i ∈ U, f i (x i)) X =
      ∏ i ∈ U, ∑ a : Atom J, wt l h (X i) a * f i (val l h a) := by
  let g : E → (J → ℝ) → ℝ := fun i x => if i ∈ U then f i x else 1
  have he (x : E → J → ℝ) : (∏ i ∈ U, f i (x i)) = ∏ i, g i (x i) := by
    simp [g,← prod_filter]
  simp_rw [he]
  rw [test_product]
  symm
  refine (prod_congr rfl (g := fun i => ∑ a : Atom J, wt l h (X i) a * g i (val l h a))
    (fun i hi => by simp [g,hi])).trans ?_
  exact prod_subset (subset_univ _) (fun i _ hi => by simp [g,hi,weight_sum hl hh])

theorem test_monomial (hl : 0 < l) (hh : 0 < h) (X : E → J → ℝ)
    (U : Finset B) (f : B → E) (g : B → J) (hf : Set.InjOn f U) :
    test l h (fun x => ∏ i ∈ U, x (f i) (g i)) X = ∏ i ∈ U, X (f i) (g i) := by
  have ht : ∃ a : E → J, ∀ i ∈ U, a (f i) = g i := by
    let a : E → J := fun e => if h : ∃ i ∈ U, f i = e then g h.choose
      else Classical.arbitrary _
    refine ⟨a,fun i hi => ?_⟩
    have hh : ∃ j ∈ U, f j = f i := ⟨i,hi,rfl⟩
    unfold a
    rw [dif_pos hh,hf hh.choose_spec.1 hi hh.choose_spec.2]
  obtain ⟨a,ha⟩ := ht
  have he (x : E → J → ℝ) : (∏ i ∈ U, x (f i) (g i)) =
      ∏ e ∈ U.image f, x e (a e) := by
    rw [prod_image hf]
    exact prod_congr rfl fun i hi => by rw [ha i hi]
  simp_rw [he]
  rw [test_subset hl hh X _ (fun i y => y (a i))]
  exact prod_congr rfl fun i _ => barycentre hl hh _ _

end Triadic.Corners
