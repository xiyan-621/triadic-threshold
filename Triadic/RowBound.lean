import Triadic.ConditionalPair

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]

theorem marginal_abs {M K : Edge V → ℝ} (hm : ∀ e, |M e| ≤ K e) (D : Finset V) (x : V) :
    |marginal M D x| ≤ density {1,0} {0} {{0,1}} (fun _ => x) (fun _ => K) +
      K (duo x x) / Fintype.card V := by
  rw [← marginal_density,marginal,marginal,single_erase (mem_univ x),sub_add_cancel,
    single,single,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  exact (sum_le_sum fun y (_ : y ∈ D) => hm (duo x y)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (abs_nonneg _).trans (hm _))

theorem arm_can : Can {0} {{0,1}} :=
  (empty_slack {0}).add (a := 1) (by simp) (by decide)

end Triadic.Names
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {K : Kernel s}

theorem Rate.divideN {b : Bool} {d : ℤ} {f : ℕ → ℝ} (h : l.Rate b d f) :
    l.Rate b (d-8) (fun i => f i / Fintype.card (s.V i)) := by
  simp_rw [s.card]
  exact h.div_t 4

theorem Major.row (h : l.Major J K) (hs : l.Readable J) (x : Point s)
    (D : ∀ i, Finset (s.V i)) :
    l.O 0 (fun i => marginal (K i) (D i) (x i)) := by
  have hh := directed_bound hs (R := {0}) (A := {1,0}) (B := {{0,1}})
    (by intro a ha;simp at ha ⊢;tauto) (by decide) arm_can (fun i _ => x i)
  apply (hh.add (l.pad_rate.divideN.up (by decide))).of_le
  filter_upwards [h] with i hi
  refine (marginal_abs hi (D i) (x i)).trans ?_
  rw [Tower.env,s.Z_diag,zero_add]
  exact le_abs_self _

theorem Readable.x_bound (h : l.Readable J) (hj : l.Below j J) :
    l.H 0 (fun i => s.x i (j i)) := by
  refine Rate.of_const (2*reserve s.K) ?_
  filter_upwards [h,hj] with i hi ht
  rw [abs_of_nonneg (s.x_nn i (j i))]
  exact s.x_limit hi ht

theorem Readable.pairX (h : l.Readable J) (hj : l.Below j J) {A R : SetOf}
    {x ρ : Pins s} (hx : ∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) :
    l.O (-8) (fun i => distinctPair (s.X i (j i)) (unused A (x i))) := by
  have hs := h.majorX hj
  have h₁ (D : ∀ i, Finset (s.V i)) := (Rate.sum (S := A)
    (F := fun i a => marginal (s.X i (j i)) (D i) (x i a))
    (fun a _ => hs.row h (fun i => x i a) D)).divideN
  have h₂ : l.O 0 (fun i =>
      single (unused A (x i)) (fun z => s.X i (j i) (duo z z))) := by
    apply (h.x_bound hj).soft.of_le
    refine Eventually.of_forall fun i => ?_
    simp only [single,Tower.X,s.B_diag,zero_sub,sum_const,nsmul_eq_mul,abs_div,abs_mul,
      Nat.abs_cast,abs_neg]
    rw [div_le_iff₀ (show 0 < (Fintype.card (s.V i):ℝ) by exact_mod_cast Fintype.card_pos)]
    rw [mul_comm |s.x i (j i)|]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (abs_nonneg _)
  apply (((Rate.zero.sub (h₁ (fun _ => univ))).sub (h₁ (fun i =>
    unused A (x i)))).sub h₂.divideN).of_eq
  exact hx.mono fun i hi => by rw [distinct_formula hi,s.mean_X]

end Triadic.Fine.Cut
