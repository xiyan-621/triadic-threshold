import Triadic.Units

/-! Overlap estimates with an arbitrary fixed set of marked vertices. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {c s H δ : ℝ} {m M D : ℕ} {Z X : Finset V}

def totalColours (A : Palette) : ℝ := ∑ j ∈ Icc 0 A.k, (A.colours j:ℝ)

def ticket (s H : ℝ) (X : Finset V) (v : V) := if v ∈ X then H^2 else (H/s)^2

def weightPage (s H : ℝ) (X W : Finset V) := ∏ v ∈ W, ticket s H X v

theorem ticket_nn (s H : ℝ) (X : Finset V) (v : V) : 0 ≤ ticket s H X v := by
  unfold ticket;split <;> positivity

theorem page_nn (s H : ℝ) (X W : Finset V) : 0 ≤ weightPage s H X W :=
  prod_nonneg fun v _ => ticket_nn s H X v

theorem page_split (s H : ℝ) (X W : Finset V) :
    weightPage s H X W = (H/s)^(2*(W \ X).card) * (H^2)^(W ∩ X).card := by
  unfold weightPage
  have hh := prod_union (f := ticket s H X) (disjoint_sdiff_inter W X)
  rw [sdiff_union_inter] at hh
  rw [hh,prod_congr (f := ticket s H X) (s₁ := W \ X) (g := fun _ => (H/s)^2) rfl
    (fun v hv => if_neg (mem_sdiff.mp hv).2),
    prod_congr (f := ticket s H X) (s₁ := W ∩ X) (g := fun _ => H^2) rfl
    (fun v hv => if_pos (mem_inter.mp hv).2),prod_const,prod_const,pow_mul]

theorem ticket_sum (hs : 0 < s) (hz : (Z.card:ℝ) ≤ s^2) (hx : X.card ≤ D) (H : ℝ) :
    ∑ v ∈ Z, ticket s H X v ≤ ((D:ℝ)+1)*H^2 := by
  have hh := sum_union (f := ticket s H X) (disjoint_sdiff_inter Z X)
  rw [sdiff_union_inter] at hh
  rw [hh,sum_congr (f := ticket s H X) (s₁ := Z \ X) (g := fun _ => (H/s)^2) rfl
    (fun v hv => if_neg (mem_sdiff.mp hv).2),
    sum_congr (f := ticket s H X) (s₁ := Z ∩ X) (g := fun _ => H^2) rfl
    (fun v hv => if_pos (mem_inter.mp hv).2),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have a : ((Z \ X).card:ℝ) ≤ s^2 := (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hz
  have b : ((Z ∩ X).card:ℝ) ≤ D :=
    Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hx)
  exact (add_le_add (mul_le_mul_of_nonneg_right a (sq_nonneg _))
    (mul_le_mul_of_nonneg_right b (sq_nonneg _))).trans (by field_simp; exact le_of_eq (by ring))

def charge (A : Palette) (H : ℝ) (D : ℕ) := totalColours A * (((D:ℝ)+1)*H^2)^A.k

theorem charge_nn (A : Palette) (H : ℝ) (D : ℕ) : 0 ≤ charge A H D := by
  unfold charge totalColours
  positivity

theorem marked_sum (A : Palette) (hs : 0 < s) (hH : 1 ≤ H)
    (hz : (Z.card:ℝ) ≤ s^2) (hx : X.card ≤ D) :
    ∑ r ∈ menu A ∅ Z, weightPage s H X r.1 ≤ charge A H D := by
  rw [menu,sum_biUnion (groups_disjoint _ _ _),charge,totalColours,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [groups,sdiff_empty,sum_product]
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := esymm_factorial Z (ticket s H X) (ticket_nn s H X) j
  have h₂ : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h₃ : 1 ≤ ((D:ℝ)+1)*H^2 :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hH)
  have h₄ : 0 ≤ ∑ v ∈ Z, ticket s H X v := sum_nonneg fun v _ => ticket_nn _ _ _ _
  exact (le_mul_of_one_le_left (sum_nonneg fun W _ => page_nn _ _ _ W) h₂).trans <|
    h₁.trans <| (pow_le_pow_left₀ h₄ (ticket_sum hs hz hx H) j).trans
      (pow_le_pow_right₀ h₃ (mem_Icc.mp hj).2)

/-- Conditions shared across the construction of every root family. -/
structure BookBudget (V : Type) [Fintype V] (A : Palette) (s c H δ : ℝ) (M D : ℕ) : Prop where
  size : (Fintype.card V:ℝ) ≤ s^2
  rate : 0 < c
  bound : 1 ≤ H
  scale : H ≤ s
  maxMass : massZ A c M 1 ≤ H
  slack : 0 ≤ δ
  small : δ ≤ 1
  internal : c/s*charge A H D ≤ δ
  external : 1/s*charge A H D ≤ δ
  enough : ∀ B : Finset V, B.card ≤ D → ∀ j ≤ A.k,
    (1-δ)*((s^2)^j/j.factorial) ≤ ((univ \ B).card.choose j:ℝ)

theorem BookBudget.pos [Fintype V] (u : BookBudget V A s c H δ M D) : 0 < s :=
  one_pos.trans_le (u.bound.trans u.scale)

end Triadic
