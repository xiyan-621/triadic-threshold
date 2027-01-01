import Triadic.Strategy

/-!
# A multivariate finite martingale comparison

One coordinate of an array is a whole row of real numbers indexed by J.
It is sufficient that each step updates only one row and that each entry
of that row preserves its mean. The entries within a row may be dependent.
On the box [-l,h] the auxiliary distribution at a row chooses one column
uniformly, sets it to an endpoint multiplied by the column count, and
sets the other columns to zero. This makes its probabilities affine
in the entire row. In particular it also handles snapshots at different times.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {E J : Type} [Fintype E] [Fintype J] [Nonempty J] {l h : ℝ}

abbrev Atom (J : Type) := J × Bool

def wt (l h : ℝ) (x : J → ℝ) (a : Atom J) :=
  (if a.2 then x a.1+l else h-x a.1) / ((h+l)*Fintype.card J)

def val (l h : ℝ) (a : Atom J) (j : J) :=
  if a.1 = j then (Fintype.card J:ℝ)*(if a.2 then h else -l) else 0

theorem weight_nonneg {x : J → ℝ} (hl : 0 < l) (hh : 0 < h)
    (hx : ∀ j, x j ∈ Set.Icc (-l) h) (a : Atom J) : 0 ≤ wt l h x a := by
  unfold wt
  refine div_nonneg ?_ (by positivity)
  split
  · linarith only [(hx a.1).1]
  · exact sub_nonneg.mpr (hx a.1).2

theorem weight_sum (hl : 0 < l) (hh : 0 < h) (x : J → ℝ) :
    ∑ a : Atom J, wt l h x a = 1 := by
  have hc : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,wt, Bool.false_eq_true, if_false,if_true, ← add_div]
  have ht (j : J) : x j + l + (h - x j) = h+l := by ring
  simp only [ht,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem barycentre (hl : 0 < l) (hh : 0 < h) (x : J → ℝ) (j : J) :
    ∑ a : Atom J, wt l h x a * val l h a j = x j := by
  have hc : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type,sum_eq_single j]
  · simp only [Fintype.sum_bool,wt,val,Bool.false_eq_true,if_false,if_true]
    field_simp
    ring
  · intro b _ hn
    simp [val,hn]
  · simp

omit [Nonempty J] in
theorem weight_affine {x y z : J → ℝ} {p : ℝ}
    (he : ∀ j, (1-p)*y j+p*z j=x j) (l h : ℝ) (a : Atom J) :
    (1-p)*wt l h y a + p*wt l h z a = wt l h x a := by
  unfold wt
  rw [← he a.1]
  split <;> ring

def prob (l h : ℝ) (X : E → J → ℝ) (a : E → Atom J) :=
  ∏ i, wt l h (X i) (a i)

def test (l h : ℝ) (F : (E → J → ℝ) → ℝ) (X : E → J → ℝ) :=
  ∑ a : E → Atom J, prob l h X a * F (fun i => val l h (a i))

omit [Nonempty J] in
theorem test_step (l h : ℝ) (F : (E → J → ℝ) → ℝ) {p : ℝ} {X Y Z : E → J → ℝ}
    (i : E) (hs : ∀ e, e ≠ i → Y e = X e ∧ Z e = X e)
    (he : ∀ j, (1-p)*Y i j+p*Z i j=X i j) :
    (1-p)*test l h F Y + p*test l h F Z = test l h F X := by
  unfold test
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  congr 1
  let B : Finset E := univ.erase i
  have hY := prod_congr (s₁ := B) (s₂ := B) (f := fun e => wt l h (Y e) (a e))
    (g := fun e => wt l h (X e) (a e)) rfl (fun e he' => by dsimp only; rw [(hs e (mem_erase.mp he').1).1])
  have hZ := prod_congr (s₁ := B) (s₂ := B) (f := fun e => wt l h (Z e) (a e))
    (g := fun e => wt l h (X e) (a e)) rfl (fun e he' => by dsimp only; rw [(hs e (mem_erase.mp he').1).2])
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun e => wt l h (Z e) (a e)) (mem_univ i),
    ← mul_prod_erase _ (fun e => wt l h (X e) (a e)) (mem_univ i),
    hY,hZ,← mul_assoc,← mul_assoc,← add_mul,weight_affine he]

theorem prob_sum (hl : 0 < l) (hh : 0 < h) (X : E → J → ℝ) :
    ∑ a, prob l h X a = 1 := by
  rw [show (∑ a, prob l h X a) = (∏ i, ∑ a, wt l h (X i) a) from
    (Fintype.prod_sum (κ := fun _ : E => Atom J) (fun i a => wt l h (X i) a)).symm]
  simp only [weight_sum hl hh, prod_const_one]

theorem prob_nonneg (hl : 0 < l) (hh : 0 < h) {X : E → J → ℝ}
    (hx : ∀ i j, X i j ∈ Set.Icc (-l) h) (a : E → Atom J) :
    0 ≤ prob l h X a :=
  prod_nonneg fun i _ => weight_nonneg hl hh (hx i) _

end Triadic.Corners
