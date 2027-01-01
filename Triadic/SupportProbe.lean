import Triadic.PatternFamily

/-!
# Positive upper tests for uncentred counts, including dense patterns

The last column of the tape follows the live innovation until the prescribed
horizon. Adding l makes it a nonnegative majorant of every earlier indicator.
No orientation is needed for this estimate.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V] {A : SetOf} {B : Edges}
  {l t u : ℝ}

def positiveTest (l : ℝ) (A : SetOf) (B : Edges) (q : ℕ) (X : Tape V) :=
  ∑ x ∈ inj V A, ∏ e ∈ B, (X (edge x e) q+l)

omit [Fintype V] [Nonempty V] in
theorem product_update {E : Type} (B : Finset E) (g : E → Edge V)
    (hi : Set.InjOn g B) (q : ℕ) (l : ℝ) : AffineProbe
      (fun X : Tape V => ∏ e ∈ B, (X (g e) q+l)) := by
  intro X Y Z i p hs he
  dsimp only
  have aux (D : Finset E) (h : ∀ e ∈ D, g e ≠ i) :
      (∏ e ∈ D, (Y (g e) q+l)) = (∏ e ∈ D, (X (g e) q+l)) ∧
      (∏ e ∈ D, (Z (g e) q+l)) = ∏ e ∈ D, (X (g e) q+l) := by
    constructor
    · exact prod_congr rfl fun e hd => by rw [(hs _ (h e hd)).1]
    · exact prod_congr rfl fun e hd => by rw [(hs _ (h e hd)).2]
  by_cases h : ∃ e ∈ B, g e = i
  · obtain ⟨e,he',rfl⟩ := h
    have hd : ∀ a ∈ B.erase e, g a ≠ g e := fun a ha heq =>
      (mem_erase.mp ha).1 (hi (mem_erase.mp ha).2 he' heq)
    obtain ⟨h₁,h₂⟩ := aux _ hd
    rw [← mul_prod_erase B (fun e => Y (g e) q+l) he',
      ← mul_prod_erase B (fun e => Z (g e) q+l) he',
      ← mul_prod_erase B (fun e => X (g e) q+l) he',h₁,h₂,← he q]
    ring
  push_neg at h
  rw [(aux B h).1,(aux B h).2,← add_mul,sub_add_cancel,one_mul]

theorem positive_valid (hb : pts B ⊆ A) (q : ℕ) (l : ℝ) :
    ValidProbe (V := V) l (positiveTest l A B q) := by
  apply ValidProbe.total (U := inj V A)
    (F := fun x X => ∏ e ∈ B, (X (edge x e) q+l))
  intro x hx
  refine ⟨product_update _ _ ?_ _ _,fun X hX =>
    prod_nonneg fun e _ => by linarith only [(hX (edge x e) q).1]⟩
  intro e he f hf
  exact edge_inj (inj_iff.mp hx).2 ((pts_edge he).trans hb) ((pts_edge hf).trans hb)

theorem positive_start (hl : 0 < l) (A : SetOf) (B : Edges) (q : ℕ) :
    positiveTest l A B q (0 : Tape V) ≤ (Fintype.card V:ℝ)^A.card*l^B.card := by
  have hc : (inj V A).card ≤ (Fintype.card V)^A.card :=
    (card_le_card (filter_subset _ _)).trans (size_le V A)
  simp only [positiveTest,Pi.zero_apply,zero_add,prod_const,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def PositiveAccurate (l : ℝ) (A : SetOf) (B : Edges) (q : ℕ) (u : ℝ) (X : Tape V) :=
  positiveTest l A B q X ≤ u * (Fintype.card V:ℝ)^A.card*l^B.card

theorem positive_certificate (hb : pts B ⊆ A) (q : ℕ) (hl : 0 < l) (hu : 0 < u) :
    Certified (V := V) l (1/u) (PositiveAccurate l A B q u) := by
  let a := u * (Fintype.card V:ℝ)^A.card*l^B.card
  have ha : 0 < a := by have := Fintype.card_pos (α := V);unfold a;positivity
  refine ⟨_,(positive_valid hb q l).scale (inv_nonneg.mpr ha.le),?_,?_⟩
  · rw [← div_eq_inv_mul,div_le_div_iff₀ ha hu,one_mul]
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (positive_start (V := V) hl A B q) hu.le]
  · intro X _ h
    rw [← div_eq_inv_mul,div_lt_one ha] at h
    exact h.le

end Triadic.Names
