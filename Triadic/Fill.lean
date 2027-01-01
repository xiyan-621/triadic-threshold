import Triadic.PageAverage

/-! # Adjoining one or two distinct free names inside an integral -/
noncomputable section
open Finset Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} {A R S : SetOf} {u v a b : ℕ} {f g : Map V → ℝ}

theorem Local.mul (hf : Local A f) (hg : Local A g) : Local A (fun x => f x*g x) :=
  fun x y h => by dsimp only;rw [hf _ _ h,hg _ _ h]
theorem Local.add (hf : Local A f) (hg : Local A g) : Local A (fun x => f x+g x) :=
  fun x y h => by dsimp only;rw [hf _ _ h,hg _ _ h]
theorem Local.sub (hf : Local A f) (hg : Local A g) : Local A (fun x => f x-g x) :=
  fun x y h => by dsimp only;rw [hf _ _ h,hg _ _ h]
theorem Local.const (c : ℝ) : Local A (fun _ : Map V => c) := fun _ _ _ => rfl
theorem Local.eval (hu : u ∈ A) (hv : v ∈ A) (g : V → V → ℝ) :
    Local A (fun x => g (x u) (x v)) := fun _ _ h => by dsimp only;rw [h _ hu,h _ hv]

theorem Local.upd (hf : Local A f) (ha : a ∉ A) (x : Map V) (z : V) :
    f (update x a z) = f x :=
  hf _ _ fun _ hi => update_of_ne (ne_of_mem_of_not_mem hi ha) _ _

theorem word_page (huv : u ≠ v) (hua : u ≠ a) (m : Edge V → ℝ) (x : Map V) :
    word (page u v a) (fun _ => m) x = path m (x u) (x v) (x a) := by
  rw [word,page,prod_insert (by simpa using page_ne huv hua),prod_singleton,
    edge_duo,edge_duo,path]

variable [Fintype V] [Nonempty V] {ρ : Map V}
  {p q : Map V → V → ℝ}

theorem fill (hr : R ⊆ A) (ha : a ∉ A) (hf : Local A f)
    (hp : ∀ z, Local A (fun x => p x z)) :
    mass A R ρ (fun x => f x * single (unused A x) (p x)) =
      mass (insert a A) R ρ (fun x => f x * p x (x a)) := by
  rw [integrate_new ha hr]
  refine mass_congr fun x _ => ?_
  rw [single,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [hf.upd ha,update_self]
  exact congrArg (fun y => f x*y) ((hp z).upd ha x z).symm

theorem fill_two (hr : R ⊆ A) (ha : a ∉ A) (hb : b ∉ insert a A) (hf : Local A f)
    (hp : ∀ z, Local A (fun x => p x z)) (hq : ∀ z, Local A (fun x => q x z)) :
    mass A R ρ (fun x => f x * twin (unused A x) (p x) (q x)) =
      mass (insert b (insert a A)) R ρ (fun x => f x * (p x (x a)*q x (x b))) := by
  rw [integrate_new hb (hr.trans (subset_insert _ _)),integrate_new ha hr]
  refine mass_congr fun x _ => ?_
  rw [twin,single,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [unused_step ha,single,← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have hab : a ≠ b := ne_of_mem_of_not_mem (mem_insert_self _ _) hb
  have hb' : b ∉ A := fun h => hb (mem_insert_of_mem h)
  have he (p : Map V → V → ℝ) (hp : ∀ z, Local A (fun x => p x z)) (w : V) :
      p (update (update x a z) b y) w = p x w :=
    ((hp w).upd hb' _ y).trans ((hp w).upd ha _ z)
  rw [hf.upd hb',hf.upd ha,update_self,update_of_ne hab,update_self,he p hp,he q hq]

theorem fill_path (hr : R ⊆ A) (ha : a ∉ A) (hu : u ∈ A) (hv : v ∈ A) (hf : Local A f)
    (m : Edge V → ℝ) :
    mass A R ρ (fun x => f x * single (unused A x) (path m (x u) (x v))) =
      mass (insert a A) R ρ (fun x => f x * path m (x u) (x v) (x a)) :=
  fill hr ha hf (fun z => Local.eval hu hv (fun u v => path m u v z))

theorem fill_square (hr : R ⊆ A) (ha : a ∉ A) (hb : b ∉ insert a A)
    (hu : u ∈ A) (hv : v ∈ A) (hf : Local A f) (m : Edge V → ℝ) :
    mass A R ρ (fun x => f x * twin (unused A x) (path m (x u) (x v))
        (path m (x u) (x v))) =
      mass (insert b (insert a A)) R ρ (fun x => f x *
        (path m (x u) (x v) (x a)*path m (x u) (x v) (x b))) :=
  fill_two hr ha hb hf (fun z => Local.eval hu hv (fun u v => path m u v z))
    (fun z => Local.eval hu hv (fun u v => path m u v z))

end Triadic.Names
