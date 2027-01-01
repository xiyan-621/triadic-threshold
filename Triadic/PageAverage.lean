import Triadic.WidePage

/-! # Summing over one or two pages without replacement -/
noncomputable section
open Finset Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} {x y z : V}

def duo (x y : V) : Edge V := {x,y}
theorem duo_swap (x y : V) : duo x y = duo y x := pair_comm _ _
theorem duo_size (h : x ≠ y) : (duo x y).card = 2 := card_pair h
theorem edge_duo (x : Map V) (u v : ℕ) : edge x {u,v} = duo (x u) (x v) :=
  edge_image x u v

def path (m : Edge V → ℝ) (x y z : V) := m (duo x z) * m (duo y z)

variable [Fintype V] {D : Finset V} {f g : V → ℝ}
def freePair (x y : V) : Finset V := univ \ duo x y
def single (D : Finset V) (f : V → ℝ) : ℝ := (∑ z ∈ D, f z) / Fintype.card V
def twin (D : Finset V) (f g : V → ℝ) : ℝ :=
  single D fun x => f x * single (D.erase x) g
def cone (m : Edge V → ℝ) (x y : V) :=
  single (freePair x y) (path m x y)
def squareBook (m : Edge V → ℝ) (x y : V) :=
  twin (freePair x y) (path m x y) (path m x y)

theorem single_eq (h : ∀ z ∈ D, f z = g z) : single D f = single D g := by
  unfold single;rw [sum_congr rfl h]
theorem single_add (D : Finset V) (f g : V → ℝ) :
    single D (fun z => f z + g z) = single D f + single D g := by
  simp only [single,sum_add_distrib,add_div]
theorem single_sub (D : Finset V) (f g : V → ℝ) :
    single D (fun z => f z - g z) = single D f - single D g := by
  simp only [single,sum_sub_distrib,sub_div]
theorem single_smul (D : Finset V) (c : ℝ) (f : V → ℝ) :
    single D (fun z => c * f z) = c * single D f := by
  simp only [single,← mul_sum,mul_div_assoc]
theorem single_mul (D : Finset V) (f : V → ℝ) (c : ℝ) :
    single D (fun z => f z * c) = single D f * c := by
  simp only [single,← sum_mul,div_mul_eq_mul_div]

theorem single_erase (h : x ∈ D) (f : V → ℝ) :
    single (D.erase x) f = single D f - f x / Fintype.card V := by
  rw [single,sum_erase_eq_sub h,sub_div,single]

theorem twin_id (D : Finset V) (f g : V → ℝ) :
    twin D f g = single D f * single D g -
      single D (fun z => f z*g z) / Fintype.card V := by
  rw [twin,div_eq_mul_inv,← single_mul,← single_mul,← single_sub]
  apply single_eq
  intro z hz
  rw [single_erase hz]
  ring

theorem twin_swap (D : Finset V) (f g : V → ℝ) : twin D f g = twin D g f := by
  rw [twin_id,twin_id,mul_comm (single D f)]
  simp only [mul_comm (f _) (g _)]

theorem twin_add (D : Finset V) (f g h : V → ℝ) :
    twin D (fun z => f z + g z) h = twin D f h + twin D g h := by
  simp only [twin,add_mul,single_add]
theorem twin_smul (D : Finset V) (c : ℝ) (f g : V → ℝ) :
    twin D (fun z => c*f z) g = c*twin D f g := by
  simp only [twin,mul_assoc,single_smul]

def piece (x : Map V) (f : V → ℝ) (a : ℕ) := f (x a)/(Fintype.card V:ℝ)

variable [Nonempty V] {A R : SetOf} {ρ ξ : Map V} {u v a : ℕ}

omit [Nonempty V] in
theorem unused_step (ha : a ∉ A) (ξ : Map V) (z : V) :
    unused (insert a A) (update ξ a z) = (unused A ξ).erase z := by
  ext y
  rw [mem_unused,mem_erase,mem_unused]
  simp only [forall_mem_insert,update_self]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    by rw [update_of_ne (ne_of_mem_of_not_mem hi ha)]

theorem single_split (hx : ξ ∈ pinned A R ρ) (hu : u ∈ A) (hv : v ∈ A) (f : V → ℝ) :
    single (freePair (ξ u) (ξ v)) f = single (unused A ξ) f +
      ∑ a ∈ A \ {u,v}, piece ξ f a := by
  have hh : ({u,v} : Edge ℕ) ⊆ A := insert_subset hu (singleton_subset_iff.mpr hv)
  have h : (A \ {u,v}).image ξ = A.image ξ \ duo (ξ u) (ξ v) := by
    rw [image_sdiff_of_injOn (pinned_inj hx) hh];simp [duo]
  have hd : (A \ {u,v}).image ξ ⊆ freePair (ξ u) (ξ v) := by
    rw [h];exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have he : freePair (ξ u) (ξ v) \ (A \ {u,v}).image ξ = unused A ξ := by
    have hsub : duo (ξ u) (ξ v) ⊆ A.image ξ := by
      rw [← edge_duo];exact image_subset_image hh
    rw [h]
    ext z
    simp only [freePair,unused,mem_sdiff,mem_univ,true_and]
    have := @hsub z
    tauto
  have hi := (pinned_inj hx).mono (coe_subset.mpr (show A \ {u,v} ⊆ A from sdiff_subset))
  unfold single piece
  rw [← sum_sdiff hd,he,sum_image hi,add_div]
  simp only [div_eq_mul_inv,sum_mul]

theorem twin_split (hx : ξ ∈ pinned A R ρ) (hu : u ∈ A) (hv : v ∈ A) (f g : V → ℝ) :
    twin (freePair (ξ u) (ξ v)) f g = twin (unused A ξ) f g +
      (∑ a ∈ A \ {u,v}, piece ξ f a)*single (freePair (ξ u) (ξ v)) g +
      (∑ a ∈ A \ {u,v}, piece ξ g a)*single (freePair (ξ u) (ξ v)) f -
      (∑ a ∈ A \ {u,v}, piece ξ f a)*(∑ a ∈ A \ {u,v}, piece ξ g a) -
      ∑ a ∈ A \ {u,v}, piece ξ f a * piece ξ g a := by
  rw [twin_id,twin_id,single_split hx hu hv,single_split hx hu hv,
    single_split hx hu hv]
  have he : (∑ a ∈ A \ {u,v}, piece ξ (fun z => f z*g z) a)/(Fintype.card V:ℝ) =
      ∑ a ∈ A \ {u,v}, piece ξ f a * piece ξ g a := by
    simp only [div_eq_mul_inv,piece,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [add_div,he]
  ring

end Triadic.Names
