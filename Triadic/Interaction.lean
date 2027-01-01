import Triadic.Innovation

/-!
# Finite second moment with an adaptive success budget

The sum of products of distinct innovations is a martingale. The extra
linear term in 'quadraticFund' lets the sum of the squares be bounded at every
prefix, even when the individual numbers of failures are not deterministic.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {M : ℕ} {p : ℝ}

def balanceSum (A : Palette) (p : ℝ) (S I : Cert V) :=
  ∑ e ∈ allPairs V, innovation A p S I e

def quadraticFund (A : Palette) (p : ℝ) (M : ℕ) (S I : Cert V) :=
  2*M + balanceSum A p S I ^ 2 - balanceSum A p S I -
    ∑ e ∈ allPairs V, innovation A p S I e ^ 2

theorem quadraticFund_start (A : Palette) (p : ℝ) (M : ℕ) :
    quadraticFund (V := V) A p M ∅ (coords V A) = 2*M := by
  simp [quadraticFund,balanceSum,innovation_initial]

theorem quadraticFund_step (M : ℕ) (h : Observed A S I) (hi : i ∈ I)
    (he : eligible A (graph A S) i) (hp' : p < 1) :
    (1-p)*quadraticFund A p M S (I.erase i) + p*quadraticFund A p M (insert i S) (I.erase i) =
    quadraticFund A p M S I := by
  let B := (allPairs V).erase i.1
  let a := innovation A p S I
  let b := innovation A p S (I.erase i)
  let c := innovation A p (insert i S) (I.erase i)
  let D := fun (f : Edge V → ℝ) =>
    2*(M:ℝ) + (∑ e ∈ allPairs V, f e)^2 - (∑ e ∈ allPairs V, f e) -
      ∑ e ∈ allPairs V, f e ^ 2
  have hD (f : Edge V → ℝ) (hf : ∀ e ∈ B, f e = a e) :
      D f = 2*M + (∑ e ∈ B, a e)^2 - (∑ e ∈ B, a e) - (∑ e ∈ B, a e ^ 2) +
        (2*(∑ e ∈ B, a e) - 1)*f i.1 := by
    have hj : i.1 ∈ allPairs V := mem_allPairs.mpr he.1.1
    unfold D
    rw [← sum_erase_add _ f hj,← sum_erase_add _ (fun e => f e ^ 2) hj,
      sum_congr (s₁ := B) (g := a) rfl hf,
      sum_congr (s₁ := B) (f := fun e => f e ^ 2) (g := fun e => a e ^ 2) rfl
        (fun e he => congrArg (· ^ 2) (hf e he))]
    ring
  change (1-p)*D b + p*D c = D a
  rw [hD b (fun _ he' => (innovation_fixed h hi he p (Ne.symm (mem_erase.mp he').1)).1),
    hD c (fun _ he' => (innovation_fixed h hi he p (Ne.symm (mem_erase.mp he').1)).2),
    hD a (fun _ _ => rfl)]
  have hstep : (1-p)*b i.1 + p*c i.1 = a i.1 := innovation_step h hi he hp'
  rw [← hstep]
  ring

def BoundedOdds (A : Palette) (p : ℝ) (S I : Cert V) :=
  ∀ e ∈ allPairs V, e ∉ graph A S → odds p (asked A I e).card ≤ 1

theorem square_plus_linear (hp : 0 ≤ p) (hp' : p < 1)
    (ho : BoundedOdds A p S I) :
    (∑ e ∈ allPairs V, innovation A p S I e ^ 2) + balanceSum A p S I ≤
      2*(graph A S).card := by
  have ha : (allPairs V).filter (· ∈ graph A S) = graph A S :=
    by ext e; rw [mem_filter];exact ⟨And.right,fun h => ⟨filter_subset _ _ h,h⟩⟩
  rw [balanceSum, ← sum_add_distrib]
  calc
    _ ≤ ∑ e ∈ allPairs V, if e ∈ graph A S then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro e he
      by_cases hn : e ∈ graph A S
      · norm_num [innovation,hn]
      simp only [innovation,if_neg hn]
      have h0 := odds_nn hp hp' (asked A I e).card
      nlinarith [ho e he hn]
    _ = _ := by rw [← sum_filter,ha,sum_const,nsmul_eq_mul,mul_comm]

theorem square_le_quadraticFund (hp : 0 ≤ p) (hp' : p < 1)
    (hm : (graph A S).card ≤ M) (ho : BoundedOdds A p S I) :
    balanceSum A p S I ^ 2 ≤ quadraticFund A p M S I := by
  unfold quadraticFund
  linarith only [square_plus_linear hp hp' ho, Nat.cast_le (α := ℝ) |>.mpr hm]

end Triadic
