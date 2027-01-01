import Triadic.Multiplicity

/-!
# Counting by the support of the free labels

The image of m positions costs at most N^d choices if it has d elements.
The remaining factor is independent of the size of the ambient space.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {U V Ω : Type} [Fintype Ω] [Fintype V] {A : Finset U} {f : Ω → U → V}

def encoded (A : Finset U) (f : Ω → U → V) := ∀ x y, (∀ a ∈ A, f x a = f y a) → x = y

omit [Fintype V] in
theorem fixed_image (hf : encoded A f) (D : Finset V) :
    (univ.filter fun x => A.image (f x) = D).card ≤ D.card ^ A.card := by
  let X := univ.filter fun x => A.image (f x) = D
  let code (x : X) : A → D := fun a => ⟨f x.1 a.1, by
    rw [← (mem_filter.mp x.2).2]
    exact mem_image_of_mem _ a.2⟩
  have hi : Function.Injective code := by
    intro x y h
    exact Subtype.ext (hf x y (fun a ha =>
      congrArg Subtype.val (congrFun h (⟨a,ha⟩ : A))))
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hh
  exact hh

theorem label_count (hf : encoded A f) (d : ℕ) :
    (univ.filter fun x => (A.image (f x)).card = d).card ≤
      Fintype.card V ^ d * A.card ^ A.card := by
  let W := (univ : Finset V).powersetCard d
  let L := univ.filter fun x => (A.image (f x)).card = d
  let H := fun D => univ.filter fun x => A.image (f x) = D
  have hs : L ⊆ W.biUnion H := by
    intro x hx
    exact mem_biUnion.mpr ⟨A.image (f x),mem_powersetCard.mpr
      ⟨subset_univ _,(mem_filter.mp hx).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have hw : W.card ≤ Fintype.card V ^ d := by
    rw [show W = _ from rfl,card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  refine le_trans (b := ∑ _ ∈ W, A.card^A.card) (sum_le_sum ?_) ?_
  · intro D hD
    by_cases h : (H D).Nonempty
    · obtain ⟨x,hx⟩ := h
      have hle : D.card ≤ A.card := (mem_filter.mp hx).2 ▸ card_image_le
      exact (fixed_image hf D).trans (Nat.pow_le_pow_left hle _)
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty];exact zero_le _
  · simpa using Nat.mul_le_mul_right (A.card^A.card) hw

def labCost (m : ℕ) : ℝ := (m+1:ℕ)*(m:ℝ)^m

theorem weighted_images (hf : encoded A f) {t : ℝ} (ht : 1 ≤ t)
    (hn : (Fintype.card V:ℝ) ≤ t^4) :
    (∑ x, 1/(t^4)^(A.image (f x)).card) ≤ labCost A.card := by
  let d := fun x => (A.image (f x)).card
  have hd : ∀ x ∈ (univ : Finset Ω), d x ∈ range (A.card+1) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le card_image_le)
  have hp : 0 < t := one_pos.trans_le ht
  change (∑ x, 1/(t^4)^(d x)) ≤ _
  rw [← sum_fiberwise_of_maps_to hd]
  calc
    _ ≤ ∑ _ ∈ range (A.card+1), (A.card:ℝ)^A.card := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_congr rfl (g := fun _ => 1/(t^4)^k) (fun x hx => by rw [(mem_filter.mp hx).2]),
        sum_const,nsmul_eq_mul,← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
      have hc : ((univ.filter fun x => d x = k).card:ℝ) ≤
          (Fintype.card V:ℝ)^k*(A.card:ℝ)^A.card := by exact_mod_cast label_count hf k
      rw [mul_comm]
      exact hc.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (by positivity))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];rfl

end Triadic.Corners
