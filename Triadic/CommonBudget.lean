import Triadic.Strategy

/-! # The number of common neighbours during exploration

A query can create a common neighbour only if the other side of that wedge
is already present. Its cost in the exponential test is paid regardless of
the answer. Counts include earlier queries, which only makes the bound safer.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {G H : Graph V} {x y : V}

def adj (G : Graph V) (x z : V) := flag (({x,z} : Edge V) ∈ G)
def co (G : Graph V) (x y : V) := ∑ z, adj G x z * adj G y z

def sideCost (A : Palette) (I : Cert V) (G : Graph V) (x y : V) :=
  ∑ z, adj G y z * (asked A I {x,z}).card

def pairCost (A : Palette) (I : Cert V) (G : Graph V) (x y : V) :=
  sideCost A I G x y + sideCost A I G y x

def active (G : Graph V) (e : Edge V) (x y : V) :=
  ∑ z, adj G y z * flag (e = {x,z})

omit [Fintype V] in
theorem pair_right_cancel {x a b : V} (he : ({x,a} : Edge V) = {x,b}) : a = b := by
  have ha : a = x ∨ a = b := by
    simpa using (he ▸ mem_insert_of_mem (mem_singleton_self a) : a ∈ ({x,b} : Edge V))
  have hb : b = x ∨ b = a := by
    simpa using (he.symm ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ ({x,a} : Edge V))
  rcases ha with rfl|h
  · rcases hb with rfl|rfl <;> rfl
  exact h

theorem active_range (G : Graph V) (e : Edge V) (x y : V) :
    active G e x y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)),?_⟩
  unfold active
  calc
    _ ≤ ∑ z, flag (e = {x,z}) := sum_le_sum fun z _ =>
      mul_le_of_le_one_left (flag_nn _) (flag_le _)
    _ ≤ 1 := by
      rw [sum_flag_card,Nat.cast_le_one,card_le_one]
      intro a ha b hb
      exact pair_right_cancel ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

omit [Fintype V] in
theorem adj_insert (G : Graph V) (e : Edge V) (x z : V) :
    adj (insert e G) x z ≤ adj G x z + flag (e = {x,z}) := by
  by_cases h : e = {x,z}
  · rw [flag_true h]
    exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
  simp [adj,Ne.symm h,flag_false h]

omit [Fintype V] in
theorem adj_mono (h : G ⊆ H) (x z : V) : adj G x z ≤ adj H x z := by
  by_cases h' : ({x,z} : Edge V) ∈ G
  · rw [adj,adj,flag_true h',flag_true (h h')]
  rw [adj,flag_false h']
  exact flag_nn _

theorem co_gain (G : Graph V) (e : Edge V) (hxy : x ≠ y) :
    co (insert e G) x y ≤ co G x y + (active G e x y + active G e y x) := by
  unfold co active
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have he : flag (e = {x,z}) * flag (e = {y,z}) = 0 := by
    rw [← flag_and]
    apply flag_false
    rintro ⟨hx,hy⟩
    rw [pair_comm x z] at hx
    rw [pair_comm y z] at hy
    exact hxy (pair_right_cancel (hx.symm.trans hy))
  have ht := mul_le_mul (adj_insert G e x z) (adj_insert G e y z)
    (flag_nn _) (add_nonneg (flag_nn _) (flag_nn _))
  linarith only [ht,he]

theorem sideCost_update (h : Observed A S I) (hi : i ∈ I) (G : Graph V) (x y : V) :
    sideCost A (I.erase i) G x y = sideCost A I G x y + active G i.1 x y := by
  unfold sideCost active
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [asked_add h hi]
  split
  next he =>
    have hn : i ∉ asked A I {x,z} := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hi
    rw [card_insert_of_not_mem hn,Nat.cast_succ,flag_true he,mul_add]
  next he => rw [flag_false he,mul_zero,add_zero]

theorem pairCost_update (h : Observed A S I) (hi : i ∈ I) (G : Graph V) (x y : V) :
    pairCost A (I.erase i) G x y =
      pairCost A I G x y + (active G i.1 x y + active G i.1 y x) := by
  rw [pairCost,pairCost,sideCost_update h hi,sideCost_update h hi]
  ring

theorem pairCost_mono (A : Palette) (I : Cert V) (h : G ⊆ H) (x y : V) :
    pairCost A I G x y ≤ pairCost A I H x y := by
  unfold pairCost sideCost
  apply add_le_add <;> exact sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (adj_mono h _ _) (Nat.cast_nonneg _)

end Triadic
