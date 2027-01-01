import Triadic.LabelSum

/-!
# Testing a sum of signed monomials

The index Ω runs over the copies of a small pattern. B records its edges
and A its free vertices. The entries in one row can refer to different
stopping times. All powers on the right use t = N^(1/4).
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {U V D E J Ω : Type} [Fintype V] [Fintype E] [Fintype J] [Nonempty J]
  [Fintype Ω] {A : Finset U} {B : Finset D}
  {f : Ω → U → V} {g : Ω → D → E} {l t L : ℝ} {k : ℕ}

def poly (B : Finset D) (g : Ω → D → E) (j : D → J) (X : E → J → ℝ) :=
  ∑ a, ∏ i ∈ B, X (g a i) (j i)

def copies (m : ℕ) (A : Finset U) := (univ : Finset (Fin m)) ×ˢ A
def labels {m : ℕ} (f : Ω → U → V) (x : Fin m → Ω) (i : Fin m × U) := f (x i.1) i.2

theorem copies_card (m : ℕ) (A : Finset U) : (copies m A).card = m*A.card := by
  rw [copies,card_product,card_univ,Fintype.card_fin]

omit [Fintype V] [Fintype Ω] in
theorem copies_encoded (m : ℕ) (hf : encoded A f) :
    encoded (copies m A) (labels f) := by
  intro x y h
  exact funext fun i => hf _ _ fun a ha => h (i,a) (mem_product.mpr ⟨mem_univ _,ha⟩)

omit [Fintype E] [Fintype J] [Nonempty J] in
theorem poly_pow (B : Finset D) (g : Ω → D → E) (j : D → J) (X : E → J → ℝ) (m : ℕ) :
    poly B g j X ^ m =
      ∑ x : Fin m → Ω, ∏ i ∈ copies m B, X (labels g x i) (j i.2) := by
  have hh := Fintype.prod_sum (κ := fun _ : Fin m => Ω)
    (fun _ a => ∏ i ∈ B, X (g a i) (j i))
  rw [prod_const,card_univ,Fintype.card_fin] at hh
  simp only [copies,prod_product]
  exact hh

def NoSingle (A : Finset U) (v : U → V) :=
  ∀ b, freq A v b ≠ 1

/-- d is the number of assigned edges per copy. -/
def Matched (m d : ℕ) (A : Finset U) (B : Finset D) (f : Ω → U → V)
    (g : Ω → D → E) :=
  ∀ x : Fin m → Ω, NoSingle (copies m B) (labels g x) →
    4*((copies m A).image (labels f x)).card + m*d ≤
      2*(m*A.card) + 2*((copies m B).image (labels g x)).card

theorem cornerCost {a b v e d : ℕ} (ht : 1 ≤ t) (hl : 0 < l) (hL : 1 ≤ L)
    (hlL : l*t^2 ≤ L) (he : e ≤ b) (hm : 4*v+d ≤ 2*a+2*e) :
    l^e * t^d ≤ (1/(t^4)^v)*(L^b*t^(2*a)) := by
  have ht0 := one_pos.trans_le ht
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < t^(2*e) by positivity)
  calc
    _ = (l*t^2)^e * t^(4*v+d) := by rw [mul_pow,← pow_mul, pow_add, pow_mul t 4];ring
    _ ≤ L^b*t^(2*a+2*e) :=
      mul_le_mul ((pow_le_pow_left₀ (by positivity) hlL _).trans (pow_le_pow_right₀ hL he))
        (pow_le_pow_right₀ ht hm) (by positivity) (by have := one_pos.trans_le hL;positivity)
    _ = _ := by rw [pow_add];ring

def bound (m a b c : ℕ) (L t : ℝ) :=
  labCost (m*a) * ((2*(c:ℝ))^(m*b)*(L^(m*b)*t^(2*(m*a))))

theorem poly_moment {d m : ℕ} (j : D → J) (hf : encoded A f) (hg : Matched m d A B f g)
    (ht : 1 ≤ t) (hn : (Fintype.card V:ℝ) ≤ t^4) (hl : 0 < l) (hl' : l ≤ 1)
    (hL : 1 ≤ L) (hlL : l*t^2 ≤ L) :
    test l 1 (fun X => (poly B g j X)^m) 0 * t^(m*d) ≤
      bound m A.card B.card (Fintype.card J) L t := by
  have ht0 := one_pos.trans_le ht
  have hL0 := one_pos.trans_le hL
  let F := fun (x : Fin m → Ω) (X : E → J → ℝ) =>
    ∏ i ∈ copies m B, X (labels g x i) (j i.2)
  let H := (2*(Fintype.card J:ℝ))^(m*B.card)*(L^(m*B.card)*t^(2*(m*A.card)))
  have hH : 0 ≤ H := by unfold H;positivity
  simp_rw [poly_pow B g j _ m]
  rw [test_sum l 1 _ _ F, sum_mul]
  calc
    _ ≤ ∑ x : Fin m → Ω, 1/(t^4)^((copies m A).image (labels f x)).card * H := by
      apply sum_le_sum
      intro x _
      by_cases hs : NoSingle (copies m B) (labels g x)
      · have hb := joint_bound hl hl' (copies m B) (labels g x) (fun i => j i.2)
        rw [copies_card] at hb
        have he : ((copies m B).image (labels g x)).card ≤ m*B.card :=
          card_image_le.trans (copies_card m B).le
        have ht' := cornerCost ht hl hL hlL he (hg x hs)
        refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb)
          (pow_nonneg ht0.le (m*d))).trans ?_
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left ht' (by positivity :
          0 ≤ (2*(Fintype.card J:ℝ))^(m*B.card))).trans ?_
        unfold H
        exact (mul_left_comm _ _ _).le
      · unfold NoSingle at hs
        push_neg at hs
        obtain ⟨e,he⟩ := hs
        have heq : test l 1 (F x) 0 = 0 :=
          joint_cancel hl _ (labels g x) (fun i => j i.2) e he
        rw [heq,zero_mul]
        positivity
    _ ≤ _ := by
      rw [← sum_mul]
      have h := weighted_images (copies_encoded m hf) ht hn
      rw [copies_card] at h
      exact mul_le_mul_of_nonneg_right h hH

end Triadic.Corners
