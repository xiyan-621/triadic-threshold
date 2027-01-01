import Triadic.AtomMoment

/-!
# Loss of free labels in an even moment

A and B are finite sets of vertex and edge occurrences across all copies.
Physical vertex labels and physical edges are their images. Every assigned
edge charges one endpoint and each vertex occurrence accepts at most two.
No independence hypothesis is involved in this counting argument.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {U V E D : Type}

def freq (A : Finset U) (f : U → V) (v : V) : ℕ :=
  (A.filter fun a => f a = v).card

theorem freq_pos {A : Finset U} {f : U → V} {v : V} (h : v ∈ A.image f) :
    0 < freq A f v := by
  obtain ⟨a,ha,eq⟩ := mem_image.mp h
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩

theorem reciprocal_count (A : Finset U) (f : U → V) :
    (∑ a ∈ A, 2/(freq A f (f a):ℝ)) = 2*(A.image f).card := by
  rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image f) (g := f)
    (fun a ha => mem_image_of_mem _ ha)]
  calc
    _ = ∑ _ ∈ A.image f, (2:ℝ) := by
      refine sum_congr rfl fun v hv => ?_
      have hh := Nat.cast_pos (α := ℝ) |>.mpr (freq_pos hv)
      rw [sum_congr rfl (g := fun _ => 2/(freq A f v:ℝ))
        (fun a ha => by rw [(mem_filter.mp ha).2]),sum_const,nsmul_eq_mul]
      change (freq A f v:ℝ)*(2/(freq A f v:ℝ)) = 2
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem two_load (A : Finset U) (B : Finset D) (w : D → U) (x : U → ℝ)
    (hw : ∀ b ∈ B, w b ∈ A) (hc : ∀ a ∈ A, freq B w a ≤ 2)
    (hn : ∀ a ∈ A, 0 ≤ x a) :
    ∑ b ∈ B, x (w b) ≤ 2 * ∑ a ∈ A, x a := by
  rw [← sum_fiberwise_of_maps_to hw,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [sum_congr rfl (g := fun _ => x a) (fun b hb => by rw [(mem_filter.mp hb).2]),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc a ha) (hn a ha)

/-- The exponent inequality for a rooted sum. D₀ consists of assigned edges. -/
theorem multiplicity_bound {A : Finset U} {B D₀ : Finset D}
    {v : U → V} {e : D → E} {w : D → U} (hd : D₀ ⊆ B)
    (hw : ∀ b ∈ D₀, w b ∈ A) (hc : ∀ a ∈ A, freq D₀ w a ≤ 2)
    (hv : ∀ a ∈ A, 2 ≤ freq A v (v a))
    (hve : ∀ b ∈ D₀, freq B e (e b) ≤ freq A v (v (w b))) :
    4*(A.image v).card + D₀.card ≤ 2*A.card + 2*(B.image e).card := by
  let x := fun a => 1 - 2/(freq A v (v a):ℝ)
  let y := fun b => 2/(freq B e (e b):ℝ)
  have hx (a) (ha : a ∈ A) : 0 ≤ x a := by
    have h : (2:ℝ) ≤ freq A v (v a) := by exact_mod_cast hv a ha
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<freq A v (v a))).mpr h)
  have hxy : (D₀.card:ℝ) ≤ 2*∑ a ∈ A, x a + ∑ b ∈ B, y b := by
    calc
      _ = ∑ _ ∈ D₀, (1:ℝ) := by simp
      _ ≤ ∑ b ∈ D₀, (x (w b) + y b) := by
        refine sum_le_sum fun b hb => ?_
        have h : (0:ℝ) < freq B e (e b) := by
          exact_mod_cast freq_pos (mem_image_of_mem e (hd hb))
        have hh : (freq B e (e b):ℝ) ≤ freq A v (v (w b)) := by exact_mod_cast hve b hb
        unfold x y
        linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) h hh]
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (two_load A D₀ w x hw hc hx)
          (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by unfold y; positivity))
  unfold x y at hxy
  rw [sum_sub_distrib,reciprocal_count,reciprocal_count,sum_const,nsmul_eq_mul] at hxy
  have hh : 4*((A.image v).card:ℝ) + D₀.card ≤ 2*A.card + 2*(B.image e).card := by
    linarith only [hxy]
  exact_mod_cast hh

end Triadic.Corners
