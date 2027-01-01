import Triadic.CommonBudget

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {G H : Graph V} {x y : V} {p r : ℝ}

def pairFund (A : Palette) (p : ℝ) (x y : V) (S I : Cert V) :=
  exp (co (graph A S) x y / 4 - p * pairCost A I (graph A S) x y)

theorem quarter_step {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 2) : exp (d/4) ≤ 1+d := by
  have h₀ := hd.1
  have h₁ := hd.2
  rw [← inv_le_inv₀ (show 0 < 1+d by linarith) (exp_pos _),← exp_neg,
    inv_le_iff_one_le_mul₀ (by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (d/4)) (by linarith))
  nlinarith

theorem exp_step {a b c d p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hd : d ∈ Set.Icc (0:ℝ) 2) (hb : b ≤ a-p*d) (hc : c ≤ a+d/4-p*d) :
    (1-p)*exp b + p*exp c ≤ exp a := by
  have hm : exp c ≤ exp (a-p*d) * exp (d/4) := by rw [← exp_add,exp_le_exp];linarith
  calc
    _ ≤ (1-p)*exp (a-p*d) + p*(exp (a-p*d) * (1+d)) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left (hm.trans
          (mul_le_mul_of_nonneg_left (quarter_step hd) (exp_pos _).le)) hp)
    _ = exp (a-p*d) * (p*d+1) := by ring
    _ ≤ exp (a-p*d) * exp (p*d) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add,sub_add_cancel]

theorem pair_fair (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1) (hxy : x ≠ y) :
    FairTest A p (pairFund A p x y) := by
  intro S I i h hi he
  have ha := active_range (graph A S) i.1 x y
  have hb := active_range (graph A S) i.1 y x
  apply exp_step hp hp' (d := active (graph A S) i.1 x y + active (graph A S) i.1 y x)
  · exact ⟨add_nonneg ha.1 hb.1,by linarith only [ha.2,hb.2]⟩
  · rw [pairCost_update h hi]
    exact le_of_eq (by ring)
  · rw [h.increase hi he]
    have hh := pairCost_mono A (I.erase i) (subset_insert i.1 (graph A S)) x y
    rw [pairCost_update h hi] at hh
    linarith only [co_gain (graph A S) i.1 hxy,mul_le_mul_of_nonneg_left hh hp]

theorem pair_initial (A : Palette) (p : ℝ) (x y : V) :
    pairFund A p x y ∅ (coords V A) = 1 := by
  simp [pairFund,graph_start,co,pairCost,sideCost,adj,flag]

theorem pair_estimate (h : pairFund A p x y S I ≤ exp r) :
    co (graph A S) x y ≤ 4*r + 4*p*pairCost A I (graph A S) x y := by
  unfold pairFund at h
  linarith only [exp_le_exp.mp h]

theorem co_card (h : Sound G) (x y : V) :
    co G x y = (neighboursOf G {x,y}).card := by
  unfold co adj
  simp_rw [← flag_and]
  rw [sum_flag_card]
  congr 2
  ext z
  rw [neighboursOf,mem_filter,mem_filter]
  simp only [mem_univ,true_and,mem_sdiff,mem_insert,mem_singleton,forall_eq_or_imp,
    forall_eq]
  refine ⟨fun hh => ⟨?_,hh⟩,And.right⟩
  rintro (rfl|rfl)
  · exact row_self h _ (mem_row.mpr hh.1)
  · exact row_self h _ (mem_row.mpr hh.2)

end Triadic
