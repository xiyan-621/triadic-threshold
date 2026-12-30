import Triadic.Growth

/-! Deleting rows with too many exceptional pairs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n r p δ : ℝ}
  {S : Cert V} {x y : V} {B : Finset V}

def badRow (A : Palette) (S : Cert V) (r : ℝ) (B : Finset V) (x : V) :=
  B.filter fun y => x ≠ y ∧ ((common A S {x,y}).card:ℝ) < r^2/8

def Dense (A : Palette) (n r : ℝ) (S : Cert V) (B : Finset V) :=
  (3/4 + 2/r)*n ≤ (B.card:ℝ) ∧ ∀ x ∈ B, ((badRow A S r B x).card:ℝ) ≤ n/r

def Core (A : Palette) (n r : ℝ) (S : Cert V) := ∃ B, Dense A n r S B

theorem Dense.big (d : Dense A n r S B) (hn : 0 ≤ n) (hr : 0 < r) :
    3*n/4 ≤ (B.card:ℝ) := by
  apply le_trans _ d.1
  nlinarith [show (0:ℝ) ≤ 2/r by positivity]

theorem prune (S : Cert V) (hr : 0 < r) (hn : 0 < n)
    (hb : (3/4+3/r)*n ≤ (B.card:ℝ)) :
    (n/r)^2 * flag (¬ Core A n r S) ≤ ∑ x ∈ B, ((badRow A S r B x).card:ℝ) := by
  by_cases h : Core A n r S
  · rw [flag_false (not_not.mpr h),mul_zero]
    exact sum_nonneg fun i _ => by positivity
  rw [flag_true h,mul_one]
  let D := B.filter fun x => n/r < ((badRow A S r B x).card:ℝ)
  have hD : n/r ≤ (D.card:ℝ) := by
    by_contra! hsmall
    apply h
    refine ⟨B \ D,?_,?_⟩
    · have hc : (B.card:ℝ) ≤ ((B \ D).card:ℝ) + D.card := by
        exact_mod_cast card_le_card_sdiff_add_card
      have eq : (3/4+3/r)*n = (3/4+2/r)*n+n/r := by ring
      linarith
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      have hrow : ((badRow A S r B x).card:ℝ) ≤ n/r :=
        le_of_not_gt fun hbad => hx' (mem_filter.mpr ⟨hx,hbad⟩)
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hrow
      exact filter_subset_filter _ sdiff_subset
  calc
    _ ≤ (D.card:ℝ) * (n/r) := by rw [sq];exact mul_le_mul_of_nonneg_right hD (by positivity)
    _ = ∑ _ ∈ D, n/r := by simp
    _ ≤ ∑ x ∈ D, ((badRow A S r B x).card:ℝ) :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem core_bound (Y : Cert V → Cert V) (hr : 0 < r) (hn : 0 < n)
    (hb : (3/4+3/r)*n ≤ (B.card:ℝ)) (hb' : (B.card:ℝ) ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : 0 ≤ δ)
    (pairs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      avg (coords V A) p (fun T => flag (((common A (Y T) {x,y}).card:ℝ) < r^2/8)) ≤ δ) :
    avg (coords V A) p (fun T => flag (¬ Core A n r (Y T))) ≤ r^2 * δ := by
  apply le_of_mul_le_mul_left _ (show 0 < (n/r)^2 by positivity)
  let I := coords V A
  calc
    _ = avg I p (fun T => (n/r)^2 * flag (¬ Core A n r (Y T))) := (avg_mul _ _ _ _).symm
    _ ≤ avg I p (fun T => ∑ x ∈ B, ((badRow A (Y T) r B x).card:ℝ)) :=
      avg_mono hp hp' fun T => prune _ hr hn hb
    _ = ∑ x ∈ B, avg I p (fun T => ((badRow A (Y T) r B x).card:ℝ)) := avg_sum _ _ _ _
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ B, δ := by
      refine sum_le_sum fun x hx => ?_
      unfold badRow
      rw [avg_count]
      refine sum_le_sum fun y hy => ?_
      by_cases hxy : x = y
      · simp only [hxy,ne_eq,not_true_eq_false,false_and,flag_false (not_false),avg_const]
        exact hd
      · simpa only [hxy,ne_eq,not_false_eq_true,true_and] using pairs x hx y hy hxy
    _ = (B.card:ℝ)^2*δ := by simp;ring
    _ ≤ n^2*δ := mul_le_mul_of_nonneg_right (by gcongr) hd
    _ = _ := by field_simp; ring


theorem Dense.reserve (d : Dense A n r S B) (hn : 16 ≤ n) (hr : 16 ≤ r)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ∃ Z : Finset V, Disjoint ({x,y} : Edge V) Z ∧ n/2 ≤ (Z.card:ℝ) ∧
      ∀ z ∈ Z, z ∈ B ∧ ∀ a ∈ ({x,y} : Edge V), r^2/8 ≤ ((common A S {a,z}).card:ℝ) := by
  let E : Edge V := {x,y}
  let D := badRow A S r B x ∪ badRow A S r B y
  have hs : n/r ≤ n/16 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hr
  have hD : (D.card:ℝ) ≤ n/8 := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    linarith [d.2 x hx,d.2 y hy]
  refine ⟨(B \ D) \ E,disjoint_sdiff_self_right,?_,?_⟩
  · have h₁ : (B.card:ℝ) ≤ ((B \ D).card:ℝ) + D.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h₂ : ((B \ D).card:ℝ) ≤ (((B \ D) \ E).card:ℝ) + E.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    rw [show E.card = 2 from card_pair hxy] at h₂
    push_cast at h₂
    linarith [d.big (by linarith) (by linarith)]
  · intro z hz
    obtain ⟨hz,hzE⟩ := mem_sdiff.mp hz
    obtain ⟨hzB,hzD⟩ := mem_sdiff.mp hz
    refine ⟨hzB,fun a ha => le_of_not_gt fun hbad => hzD ?_⟩
    have h : z ∈ badRow A S r B a :=
      mem_filter.mpr ⟨hzB,fun eq => hzE (eq ▸ ha),hbad⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_union_left _ h
    · rw [mem_singleton.mp ha] at h
      exact mem_union_right _ h

end Triadic
