import Triadic.Restriction

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {G H : Graph V}

def fills (A : Palette) (G : Graph V) (p : ℝ) :=
  avg (coords V A) p (fun S => flag (localGraph A G S = G))

theorem fills_top (V : Type) [Fintype V] (A : Palette) (p : ℝ) :
    fills A (allPairs V) p = probability V A p := by
  rw [fills,probability_avg]
  simp only [local_full,graph_iff]
  rfl

theorem inside_dep (A : Palette) (G : Graph V) :
    Depends (localTrials A G) (fun S => flag (localGraph A G S = G)) := by
  intro S T ht
  have he : S ∩ localTrials A G = T ∩ localTrials A G := by
    ext i
    by_cases hi : i ∈ localTrials A G
    · simp only [mem_inter,ht i hi]
    · simp [hi]
  dsimp only [localGraph]
  rw [he]

theorem terminal_probability (A : Palette) (hd : H ⊆ G) (p : ℝ) :
    avg (coords V A) p (fun S => flag (localGraph A G S = H)) =
      fills A H p * (1-p)^(escapes A G H).card := by
  let f := fun S => flag (localGraph A H S = H)
  let g := fun S => 1 - flag (touches (escapes A G H) S)
  have hs : Disjoint (localTrials A H) (escapes A G H) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₂).2.2.1 (mem_filter.mp h₁).2
  have hg : Depends (escapes A G H) g := by
    intro S T h
    unfold g
    exact congrArg (fun x : ℝ => 1-x) (touches_dep _ S T h)
  have eq : (fun S => flag (localGraph A G S = H)) = (fun S => f S*g S) := by
    funext S
    rw [local_law hd,flag_and]
    unfold f g
    by_cases ht : touches (escapes A G H) S <;> simp [flag,ht]
  rw [eq,(inside_dep _ _).factor hg hs]
  unfold g
  rw [avg_sub,avg_const,touch_prob _ _ _ (escape_sub _ _ _),sub_sub_cancel]
  rfl

theorem terminal_sum (A : Palette) (G : Graph V) (p : ℝ) :
    (∑ H ∈ G.powerset, fills A H p * (1-p)^(escapes A G H).card) = 1 := by
  have hh : ∀ S, (∑ H ∈ G.powerset, flag (localGraph A G S = H)) = 1 := by
    intro S
    rw [sum_eq_single (localGraph A G S)]
    · simp
    · exact fun H _ hne => flag_false (Ne.symm hne)
    · exact fun hn => False.elim (hn (mem_powerset.mpr (local_sub A G S)))
  rw [sum_congr (g := fun H => avg (coords V A) p (fun S => flag (localGraph A G S = H)))
    rfl (fun H h => (terminal_probability A (mem_powerset.mp h) p).symm),← avg_sum]
  simp only [hh,avg_const]

/-- Exact triangular recursion over subgraphs. No simulation or limiting step. -/
theorem finite_recurrence (A : Palette) (G : Graph V) (p : ℝ) :
    fills A G p = 1 -
      ∑ H ∈ G.powerset.erase G, fills A H p * (1-p)^(escapes A G H).card := by
  have he : escapes A G G = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun i hi => ?_
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact he.2.1 (mem_filter.mp hi).2
  have hh := terminal_sum A G p
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl G)),he,card_empty,pow_zero,mul_one] at hh
  exact eq_sub_of_add_eq (by rwa [add_comm])

end Triadic
