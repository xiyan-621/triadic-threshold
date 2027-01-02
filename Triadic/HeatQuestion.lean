import Triadic.StoppedHeat
import Triadic.Strategy

/-! # A scalar test on the actual adaptive trial space -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
namespace Normal.Barrier
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p h l D b : ℝ}

/-- Once any row is over the odds limit, the test is discarded on both
branches. This checks even occupied rows and is irreversible. -/
def Active (A : Palette) (p l : ℝ) (I : Cert V) :=
  ∀ e, odds p (asked A I e).card ≤ l

theorem Active.before (ho : Observed A S I) (hi : i ∈ I) (hp : 0 ≤ p) (hp' : p < 1)
    (hc : Active A p l (I.erase i)) : Active A p l I := by
  intro e
  refine le_trans (odds_mono hp hp' (card_le_card ?_)) (hc e)
  rw [asked_add ho hi]
  split
  · exact subset_insert _ _
  exact Subset.rfl

theorem balance_jumps (ho : Observed A S I) (hi : i ∈ I) (he : eligible A (graph A S) i)
    (hp' : p < 1) (h : ℝ) :
    let W := 1 + odds p (asked A I i.1).card
    h * balanceSum A p S (I.erase i) = h * balanceSum A p S I + missShift p W h ∧
    h * balanceSum A p (insert i S) (I.erase i) = h * balanceSum A p S I + W*h := by
  have hi' := mem_allPairs.mpr he.1.1
  have h₀ := sum_congr (s₁ := (allPairs V).erase i.1) rfl
    (fun e hx => (innovation_fixed ho hi he p (Ne.symm (mem_erase.mp hx).1)).1)
  have h₁ := sum_congr (s₁ := (allPairs V).erase i.1) rfl
    (fun e hx => (innovation_fixed ho hi he p (Ne.symm (mem_erase.mp hx).1)).2)
  have hm := innovation_step ho hi he hp'
  have hf : innovation A p (insert i S) (I.erase i) i.1 = 1 := if_pos (fires he)
  have hx : innovation A p S I i.1 = -odds p (asked A I i.1).card := if_neg he.2.1
  rw [hf,hx] at hm
  dsimp only [balanceSum]
  rw [← sum_erase_add _ _ hi',← sum_erase_add _ (innovation A p S I) hi',
    ← sum_erase_add _ (innovation A p (insert i S) _) hi',h₀,h₁,hf,hx]
  constructor
  · unfold missShift
    have hd := sub_pos.mpr hp'
    field_simp
    linear_combination h * hm
  ring

variable (w : Barrier D b)

def remaining (A : Palette) (h : ℝ) (S : Cert V) :=
  D + 2*w.d - (graph A S).card * h^2

def guard (l h : ℝ) (A : Palette) (p : ℝ) (S I : Cert V) :=
  if Active A p l I then w.pay (w.remaining A h S) (h * balanceSum A p S I) else 0

theorem guard_nonneg (l h : ℝ) (A : Palette) (p : ℝ) (S I : Cert V) :
    0 ≤ w.guard l h A p S I := by
  rw [guard]
  split
  · exact w.pay_nn _ _
  exact le_rfl

theorem guard_fair (hc : w.Small p l h) (A : Palette) (hp : 0 ≤ p) (hp' : p < 1) :
    FairTest (V := V) A p (w.guard l h A p) := by
  intro S I i ho hi he
  by_cases ha : Active A p l (I.erase i)
  · have hb := ha.before ho hi hp hp'
    have hj := balance_jumps ho hi he hp' h
    have hr : w.remaining A h (insert i S) = w.remaining A h S - h^2 := by
      rw [remaining,remaining,ho.increase hi he,card_insert_of_not_mem he.2.1,Nat.cast_add,
        Nat.cast_one];ring
    simp only [guard,if_pos ha,if_pos hb,hr,hj.1,hj.2]
    apply w.pay_step hc _ hp (le_add_of_nonneg_right (odds_nn hp hp' _))
    · simpa using hb i.1
    rw [remaining]
    exact sub_le_self _ (by positivity)
  rw [guard,guard,if_neg ha,if_neg ha,mul_zero,mul_zero,add_zero]
  exact w.guard_nonneg _ _ _ _ _ _

theorem guard_start (V : Type) [Fintype V] (hD : 0 < D) (hl : 0 ≤ l)
    (A : Palette) (p h : ℝ) : w.guard l h A p ∅ (coords V A) ≤ w.cost := by
  have hc : Active A p l (coords V A) := by
    intro e; simpa [asked,odds] using hl
  simp only [guard,if_pos hc,balanceSum,innovation_initial,sum_const_zero,mul_zero,
    remaining,graph_start,card_empty,Nat.cast_zero,zero_mul,sub_zero]
  exact w.start hD

end Normal.Barrier
end Triadic
