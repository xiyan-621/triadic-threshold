import Triadic.PairMeans

noncomputable section
open Finset Filter Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V] {A R : SetOf} {ρ x : Map V}
  {a b : ℕ}

def marginal (M : Edge V → ℝ) (D : Finset V) (x : V) :=
  single D (fun y => M (duo x y))
def distinctPair (M : Edge V → ℝ) (D : Finset V) :=
  single D fun x => marginal M (D.erase x) x

omit [Nonempty V] in
theorem marginal_swap (M : Edge V → ℝ) (D H : Finset V) :
    single D (marginal M H) = single H (marginal M D) := by
  unfold marginal single
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [duo_swap]

theorem single_remove (hx : x ∈ pinned A R ρ) (f : V → ℝ) :
    single (unused A x) f = single univ f - (∑ a ∈ A, f (x a))/Fintype.card V := by
  rw [single,single,split_unused hx,add_div,add_sub_cancel_right]

theorem distinct_formula (hx : x ∈ pinned A R ρ) (M : Edge V → ℝ) :
    distinctPair M (unused A x) = pairMean M -
      (∑ a ∈ A, marginal M univ (x a))/Fintype.card V -
      (∑ a ∈ A, marginal M (unused A x) (x a))/Fintype.card V -
      single (unused A x) (fun z => M (duo z z))/Fintype.card V := by
  have hh : distinctPair M (unused A x) = single (unused A x) (fun z =>
      marginal M (unused A x) z - M (duo z z)*(Fintype.card V:ℝ)⁻¹) :=
    single_eq fun _ hz => by rw [marginal,marginal,single_erase hz,div_eq_mul_inv]
  rw [hh,single_sub,single_mul,single_remove hx,marginal_swap,single_remove hx,
    ← div_eq_mul_inv]
  rfl

theorem pair_condition (hr : R ⊆ A) (ha : a ∉ A) (hb : b ∉ insert a A)
    {f : Map V → ℝ} (hf : Local A f) (M : Edge V → ℝ) :
    mass (insert b (insert a A)) R ρ (fun x => f x * M (duo (x a) (x b))) =
      mass A R ρ (fun x => f x * distinctPair M (unused A x)) := by
  rw [integrate_new hb (hr.trans (subset_insert _ _)),integrate_new ha hr]
  refine mass_congr fun x _ => ?_
  unfold distinctPair marginal single
  rw [← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [unused_step ha,← mul_div_assoc,mul_sum]
  have hab := ne_of_mem_of_not_mem (mem_insert_self _ _) hb
  have hb' : b ∉ A := fun h => hb (mem_insert_of_mem h)
  simp only [hf.upd hb',hf.upd ha,update_of_ne hab,update_self]

theorem marginal_density (M : Edge V → ℝ) (x : V) :
    marginal M (univ.erase x) x =
      density {1,0} {0} {{0,1}} (fun _ => x) (fun _ => M) := by
  have hh : Set.InjOn (fun _ : ℕ => x) (↑({0} : SetOf)) := by simp [Set.InjOn]
  rw [density,integrate_new (by decide : (1:ℕ) ∉ ({0} : SetOf)) Subset.rfl,mass_pin hh]
  have he : unused {0} (restrict {0} (fun _ => x)) = univ.erase x := by
    ext y;simp [mem_unused,mem_erase]
  rw [he,marginal,single]
  refine congrArg (fun z : ℝ => z / Fintype.card V) (sum_congr rfl fun y _ => ?_)
  rw [word,prod_singleton,edge_duo,Function.update_self,
    Function.update_of_ne (by decide : (0:ℕ) ≠ 1),restrict_in (mem_singleton_self _)]

end Triadic.Names
