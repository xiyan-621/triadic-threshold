import Triadic.BudgetFamily

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {I : Graph V} {F : Edge V → Finset (Cert V)}
  {s c H δ p : ℝ} {M D : ℕ} {e : Edge V} {R : Cert V}

def tally (I : Graph V) (F : Edge V → Finset (Cert V)) (S : Cert V) :=
  ∑ e ∈ I, X (F e) S

def allMass (I : Graph V) (F : Edge V → Finset (Cert V)) (p : ℝ) (R : Cert V) :=
  ∑ e ∈ I, condMass p R (F e)

def squares (I : Graph V) (F : Edge V → Finset (Cert V)) (S : Cert V) :=
  ∑ e ∈ I, (X (F e) S)^2

structure RootData (A : Palette) (I : Graph V) (F : Edge V → Finset (Cert V))
    (p η a : ℝ) (D : ℕ) : Prop where
  edges : Sound I
  nonnegative : 0 ≤ p
  small : p ≤ 1
  pos : 0 ≤ η
  root : 0 ≤ a
  forests : ∀ e ∈ I, ∀ T ∈ F e, SimpleTree A e {e} D T
  lower : ∀ e ∈ I, (1-η)*a ≤ condMass p ∅ (F e)
  upper : ∀ e ∈ I, ∀ R : Cert V, distinctSpines R → (support R).card ≤ D →
    condMass p R (F e) ≤ exp η*(if e ⊆ support R then 1 else a)

theorem BookBudget.roots (u : BookBudget V A s c H δ M D)
    (hp : c ≤ s) (hD : 2+A.k*M ≤ D) {η : ℝ} (he : (M:ℝ)*δ ≤ η) :
    ∃ F, RootData A (allPairs V) F (c/s) η (units A c s M 1) D := by
  have hs : Sound (allPairs V) := fun _ h => mem_allPairs.mp h
  have h : ∀ e ∈ allPairs V, ∃ F, BoundedFamily A e {e} s c δ M D F := by
    intro e he
    apply u.family le_rfl
    · intro f hf;rw [mem_singleton.mp hf];exact hs _ he
    · simp [pts]
    · rw [hs _ he];exact hD
  choose! F hf using h
  refine ⟨F,hs,div_nonneg u.rate.le u.pos.le,(div_le_one u.pos).mpr hp,
    le_trans (mul_nonneg (Nat.cast_nonneg _) u.slack) he,units_nn A u.rate.le u.pos _ _,
    fun e he => (hf e he).good,?_,?_⟩
  · intro e he'
    have hh := (hf e he').lower
    rw [card_singleton] at hh
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (units_nn A u.rate.le u.pos _ _)) hh
    have hu := one_add_mul_le_pow (show -2 ≤ -δ by linarith [u.small]) M
    rw [← sub_eq_add_neg] at hu
    linarith only [he,hu]
  intro e he' R hr hd
  have hu := (hf e he').upper R hr (support R) hd (Subset.refl _)
  have hx : (1+δ)^M ≤ exp η := by
    rw [← exp_le_exp] at he
    rw [exp_nat_mul] at he
    exact le_trans (pow_le_pow_left₀ (add_nonneg one_pos.le u.slack)
      (by rw [add_comm];exact add_one_le_exp _) M) he
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_right hx (units_nn A u.rate.le u.pos _ _))
  by_cases ht : e ⊆ support R <;> simp [outside,filter_singleton,ht]

variable {a η : ℝ}
namespace RootData
variable (h : RootData A I F p η a D)
include h

theorem legal (he : e ∈ I) (hr : R ∈ F e) : R ⊆ coords V A := by
  rintro ⟨f,r⟩ hi
  exact mem_coords.mpr ((h.forests _ he _ hr).forest.valid _ hi)

theorem expectation : avg (coords V A) p (tally I F) = allMass I F p ∅ := by
  unfold tally allMass condMass X
  simp only [sdiff_empty,avg_sum]
  refine sum_congr rfl fun e he => sum_congr rfl fun R hr => ?_
  exact avg_hit _ (h.legal he hr)

theorem lower_mean :
    (1-η)*(I.card*a) ≤ avg (coords V A) p (tally I F) := by
  rw [h.expectation]
  apply le_trans _ (sum_le_sum h.lower)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem upper_mean :
    avg (coords V A) p (tally I F) ≤ exp η*(I.card*a) := by
  rw [h.expectation]
  have hh : ∀ e ∈ I, condMass p ∅ (F e) ≤ exp η*a := by
    intro e he
    have hv : ¬e ⊆ support (∅ : Cert V) := by
      intro hs
      have := card_le_card hs
      simp [support,h.edges e he] at this
    simpa only [if_neg hv] using h.upper e he ∅ (by simp [distinctSpines]) (by simp [support])
  apply le_trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem conditional (hr : distinctSpines R) (hd : (support R).card ≤ D) :
    allMass I F p R ≤ exp η * (I.card*a+(D:ℝ)^2) := by
  let U := I.filter fun e => e ⊆ support R
  have hs : U ⊆ (support R).powersetCard 2 := by
    intro e he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,h.edges _ (mem_filter.mp he).1⟩
  have hu : (U.card:ℝ) ≤ (D:ℝ)^2 := by
    have hh := card_le_card hs
    rw [card_powersetCard] at hh
    exact_mod_cast hh.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd 2))
  have hh : allMass I F p R ≤
      ∑ e ∈ I, exp η*(a+flag (e ⊆ support R)) := by
    apply sum_le_sum
    intro e he
    refine (h.upper _ he R hr hd).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    by_cases hv : e ⊆ support R <;> simp [hv,h.root]
  apply hh.trans
  rw [← mul_sum,sum_add_distrib,sum_flag_card,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by change _ + (U.card:ℝ) ≤ _;linarith) (exp_pos _).le

end RootData
end Triadic
