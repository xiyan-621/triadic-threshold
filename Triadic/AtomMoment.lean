import Triadic.ConvexTest

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {E J B : Type} [Fintype E] [Fintype J] [Nonempty J] {l : ℝ}

theorem atom_abs (hl : 0 < l) (j : J) :
    (∑ a : Atom J, wt l 1 0 a * |val l 1 a j|) ≤ 2*l := by
  have hc : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type,sum_eq_single j]
  · simp only [Fintype.sum_bool,wt,val,Bool.false_eq_true,if_false,if_true,
      Pi.zero_apply,abs_mul,abs_neg, abs_of_pos hc,abs_of_pos hl,abs_one]
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg l) hc.le]
  · intro b _ hn
    simp [val,hn]
  · simp

omit [Nonempty J] in
theorem atom_max (hl : 0 < l) (hl' : l ≤ 1) (a : Atom J) (j : J) :
    |val l 1 a j| ≤ 2*(Fintype.card J:ℝ) := by
  unfold val
  split
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    split <;> simp only [abs_one,abs_neg,abs_of_pos hl]
    · linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
    · nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)]
  · simp

theorem atom_moment (hl : 0 < l) (hl' : l ≤ 1) {U : Finset B} (hu : U.Nonempty)
    (g : B → J) :
    |∑ a : Atom J, wt l 1 0 a * ∏ i ∈ U, val l 1 a (g i)| ≤
      (2*(Fintype.card J:ℝ))^U.card * l := by
  obtain ⟨j,hj⟩ := hu
  let D := 2*(Fintype.card J:ℝ)
  have hD : 2 ≤ D := by
    have hcard : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    unfold D
    linarith
  calc
    _ ≤ ∑ a : Atom J, |wt l 1 0 a * ∏ i ∈ U, val l 1 a (g i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Atom J, (wt l 1 0 a * |val l 1 a (g j)|) * D^(U.erase j).card := by
      refine sum_le_sum fun a _ => ?_
      have hw := weight_nonneg (J := J) hl one_pos (x := 0)
        (fun _ => ⟨neg_nonpos.mpr hl.le,zero_le_one⟩) a
      rw [abs_mul,abs_of_nonneg hw,abs_prod,← mul_prod_erase U _ hj,← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw (abs_nonneg _))
      rw [← prod_const]
      exact prod_le_prod (fun i _ => abs_nonneg _) fun i _ => atom_max hl hl' _ _
    _ ≤ (2*l)*D^(U.erase j).card := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (atom_abs hl _) (pow_nonneg (by linarith) _)
    _ ≤ D^U.card*l := by
      rw [← card_erase_add_one hj,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hD (mul_nonneg hl.le
        (pow_nonneg (show 0 ≤ D by linarith) (U.erase j).card))]

theorem joint_moment (hl : 0 < l) (U : Finset B) (f : B → E) (g : B → J) :
    test l 1 (fun x => ∏ i ∈ U, x (f i) (g i)) 0 =
      ∏ e ∈ U.image f, ∑ a : Atom J, wt l 1 0 a *
        ∏ i ∈ U.filter (fun i => f i = e), val l 1 a (g i) := by
  let G := fun e (x : J → ℝ) => ∏ i ∈ U.filter (fun i => f i = e), x (g i)
  have he (x : E → J → ℝ) : (∏ i ∈ U, x (f i) (g i)) = ∏ e ∈ U.image f, G e (x e) := by
    rw [← prod_fiberwise_of_maps_to (t := U.image f) (g := f) (fun i hi => mem_image_of_mem _ hi)
      (fun i => x (f i) (g i))]
    exact prod_congr rfl fun e _ => prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  exact test_subset hl one_pos _ _ G

theorem joint_bound (hl : 0 < l) (hl' : l ≤ 1) (U : Finset B) (f : B → E) (g : B → J) :
    |test l 1 (fun x => ∏ i ∈ U, x (f i) (g i)) 0| ≤
      (2*(Fintype.card J:ℝ))^U.card * l^(U.image f).card := by
  rw [joint_moment hl,abs_prod]
  have hv : ∑ e ∈ U.image f, (U.filter (fun i => f i = e)).card = U.card := by
    rw [sum_card_fiberwise_eq_card_filter U (U.image f) f,filter_true_of_mem (fun i hi => mem_image_of_mem _ hi)]
  calc
    _ ≤ ∏ e ∈ U.image f, ((2*(Fintype.card J:ℝ))^(U.filter (fun i => f i = e)).card * l) := by
      refine prod_le_prod (fun i _ => abs_nonneg _) ?_
      intro e he
      obtain ⟨i,hi,eq⟩ := mem_image.mp he
      exact atom_moment hl hl' ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩ g
    _ = _ := by rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,hv]

theorem joint_cancel (hl : 0 < l) (U : Finset B) (f : B → E) (g : B → J)
    (e : E) (he : (U.filter (fun i => f i = e)).card = 1) :
    test l 1 (fun x => ∏ i ∈ U, x (f i) (g i)) 0 = 0 := by
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have h := mem_filter.mp (hi.symm ▸ mem_singleton_self i :
    i ∈ U.filter (fun i => f i = e))
  have hj : e ∈ U.image f := mem_image.mpr ⟨i,h⟩
  rw [joint_moment hl]
  apply prod_eq_zero hj
  simp only [hi,prod_singleton,barycentre hl one_pos,Pi.zero_apply]

end Triadic.Corners
