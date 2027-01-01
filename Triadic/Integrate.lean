import Triadic.RateAlgebra

/-! # Normalized injective sums with pinned vertices -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]
  {A R U : SetOf} {ρ x y : Map V} {f g : Map V → ℝ}

def mass (A R : SetOf) (ρ : Map V) (f : Map V → ℝ) : ℝ :=
  (∑ x ∈ pinned A R ρ, f x) / (Fintype.card V:ℝ)^(A \ R).card

theorem mass_congr (h : ∀ x ∈ pinned A R ρ, f x = g x) :
    mass A R ρ f = mass A R ρ g := by unfold mass;rw [sum_congr rfl h]

theorem mass_mono (h : ∀ x ∈ pinned A R ρ, f x ≤ g x) :
    mass A R ρ f ≤ mass A R ρ g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mass_nonneg (h : ∀ x ∈ pinned A R ρ, 0 ≤ f x) :
    0 ≤ mass A R ρ f := div_nonneg (sum_nonneg h) (by positivity)

theorem mass_abs (f : Map V → ℝ) : |mass A R ρ f| ≤ mass A R ρ (fun x => |f x|) := by
  rw [mass,mass,abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card V:ℝ)^(A \ R).card by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem mass_dom (h : ∀ x ∈ pinned A R ρ, |f x| ≤ g x) :
    |mass A R ρ f| ≤ mass A R ρ g := (mass_abs f).trans (mass_mono h)

theorem mass_add (A R : SetOf) (ρ : Map V) (f g : Map V → ℝ) :
    mass A R ρ (fun x => f x + g x) = mass A R ρ f + mass A R ρ g := by
  simp only [mass,sum_add_distrib,add_div]
theorem mass_sub (A R : SetOf) (ρ : Map V) (f g : Map V → ℝ) :
    mass A R ρ (fun x => f x - g x) = mass A R ρ f - mass A R ρ g := by
  simp only [mass,sum_sub_distrib,sub_div]
theorem mass_smul (A R : SetOf) (ρ : Map V) (c : ℝ) (f : Map V → ℝ) :
    mass A R ρ (fun x => c * f x) = c * mass A R ρ f := by
  simp only [mass,← mul_sum,mul_div_assoc]
theorem mass_mul (A R : SetOf) (ρ : Map V) (f : Map V → ℝ) (c : ℝ) :
    mass A R ρ (fun x => f x * c) = mass A R ρ f * c := by
  simp only [mass,← sum_mul,div_mul_eq_mul_div]
theorem mass_sum {α : Type} (A R : SetOf) (ρ : Map V) (S : Finset α) (f : Map V → α → ℝ) :
    mass A R ρ (fun x => ∑ a ∈ S, f x a) = ∑ a ∈ S, mass A R ρ (fun x => f x a) := by
  unfold mass
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem pinned_inj (hx : x ∈ pinned A R ρ) : Set.InjOn x A :=
  (inj_iff.mp (pinned_iff.mp hx).1).2
theorem pinned_ass (hx : x ∈ pinned A R ρ) : x ∈ assignments V A :=
  (inj_iff.mp (pinned_iff.mp hx).1).1

theorem pin_res (hx : x ∈ pinned A R ρ) (hr : R ⊆ U) (hu : U ⊆ A) :
    restrict U x ∈ pinned U R ρ :=
  pinned_iff.mpr ⟨inj_restrict (pinned_iff.mp hx).1 hu,
    fun i hi => (restrict_in (hr hi)).trans ((pinned_iff.mp hx).2 i hi)⟩

theorem pin_fibre (hy : y ∈ pinned U R ρ) (hr : R ⊆ U) (hu : U ⊆ A) :
    (pinned A R ρ).filter (fun x => restrict U x = y) = pinned A U y := by
  ext x
  constructor
  · intro hx
    obtain ⟨h₁,rfl⟩ := mem_filter.mp hx
    exact pinned_iff.mpr ⟨(pinned_iff.mp h₁).1,fun _ hi => (restrict_in hi).symm⟩
  intro hx
  have hx' : x ∈ pinned A R ρ := pinned_iff.mpr ⟨(pinned_iff.mp hx).1,
    fun i hi => ((pinned_iff.mp hx).2 i (hr hi)).trans ((pinned_iff.mp hy).2 i hi)⟩
  exact mem_filter.mpr ⟨hx',assign_ext (pinned_ass (pin_res hx' hr hu)) (pinned_ass hy)
    fun i hi => (restrict_in hi).trans ((pinned_iff.mp hx).2 i hi)⟩

theorem disintegrate (hr : R ⊆ U) (hu : U ⊆ A) (ρ : Map V) (f : Map V → ℝ) :
    mass A R ρ f = mass U R ρ (fun y => mass A U y f) := by
  have hc : (A \ R).card = (A \ U).card + (U \ R).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hr
    have := card_sdiff_add_card_eq_card (hr.trans hu)
    omega
  have he := sum_fiberwise_of_maps_to (g := restrict U)
    (fun _ hx => pin_res (ρ := ρ) hx hr hu) f
  simp only [mass,hc,pow_add,div_mul_eq_div_div]
  rw [← he]
  congr 1
  simp only [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun y hy => by rw [pin_fibre hy hr hu]

end Triadic.Names
