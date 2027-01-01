import Triadic.Unused

/-! # Isolated names in injection averages -/
noncomputable section
open Finset Real Function Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]
  {A R U : SetOf} {ρ x y : Map V} {f g : Map V → ℝ} {a : ℕ}

theorem over_subsets {P : SetOf → Prop} (hu : U ⊆ A) (h : P U)
    (step : ∀ (a : ℕ) (B : SetOf), a ∉ B → U ⊆ B → P B → P (insert a B)) : P A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : U = A
    · exact he ▸ h
    obtain ⟨a,ha,hau⟩ := exists_of_ssubset (hu.ssubset_of_ne he)
    have hh : U ⊆ A.erase a := subset_erase.mpr ⟨hu,hau⟩
    have hp := step a (A.erase a) (not_mem_erase _ _) hh (ih _ (erase_ssubset ha) hh)
    rwa [insert_erase ha] at hp

omit [Fintype V] [Nonempty V] in
def Local (U : SetOf) (f : Map V → ℝ) : Prop :=
  ∀ x y, (∀ a ∈ U, x a = y a) → f x = f y

omit [Fintype V] [Nonempty V] in
theorem Local.mono (h : Local U f) (hu : U ⊆ A) : Local A f :=
  fun x y he => h x y fun _ hi => he _ (hu hi)

theorem mass_drop (ha : a ∉ A) (hr : R ⊆ A) (ρ : Map V) (hf : Local A f) :
    mass (insert a A) R ρ f = (1-(A.card:ℝ)/Fintype.card V) * mass A R ρ f := by
  rw [integrate_new ha hr,← mass_smul]
  apply mass_congr
  intro x hx
  have h (z : V) : f (update x a z) = f x := hf _ _ fun i hi =>
    update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
  simp only [h,sum_const,nsmul_eq_mul,card_unused_real hx]
  have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mass_drop_le (ha : a ∉ A) (hr : R ⊆ A) (ρ : Map V) (hf : Local A f) :
    |mass (insert a A) R ρ f| ≤ |mass A R ρ f| := by
  rw [mass_drop ha hr ρ hf,abs_mul]
  rcases (pinned A R ρ).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [mass,he]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨?_,by simp [div_nonneg]⟩)
  have hh : (A.card:ℝ) ≤ Fintype.card V :=
    sub_nonneg.mp ((card_unused_real hx) ▸ (Nat.cast_nonneg (α := ℝ) (unused A x).card))
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  linarith only [div_le_one_of_le₀ hh hp.le]

theorem mass_shrink (hu : U ⊆ A) (hr : R ⊆ U) (ρ : Map V) (hf : Local U f) :
    |mass A R ρ f| ≤ |mass U R ρ f| :=
  over_subsets (P := fun S => |mass S R ρ f| ≤ |mass U R ρ f|) hu le_rfl
    fun _ _ ha hs hi => (mass_drop_le ha (hr.trans hs) ρ (hf.mono hs)).trans hi

theorem full_pin (h : Set.InjOn ρ R) : pinned R R ρ = {restrict R ρ} := by
  have hr : restrict R ρ ∈ pinned R R ρ := by
    refine pinned_iff.mpr ⟨inj_iff.mpr ⟨restrict_mem _ _,?_⟩,fun _ hi => restrict_in hi⟩
    intro i hi j hj he
    rw [restrict_in hi,restrict_in hj] at he
    exact h hi hj he
  ext x
  rw [mem_singleton]
  exact ⟨fun hx => assign_ext (pinned_ass hx) (pinned_ass hr) fun i hi =>
    ((pinned_iff.mp hx).2 i hi).trans (restrict_in hi).symm,fun he => he.symm ▸ hr⟩

theorem mass_pin (h : Set.InjOn ρ R) (f : Map V → ℝ) :
    mass R R ρ f = f (restrict R ρ) := by simp [mass,full_pin h]

theorem mass_one_le (hr : R ⊆ A) (ρ : Map V) : mass A R ρ (fun _ => 1) ≤ 1 := by
  by_cases h : Set.InjOn ρ R
  · refine (le_abs_self _).trans ((mass_shrink hr Subset.rfl ρ (fun _ _ _ => rfl)).trans ?_)
    simp [mass_pin h]
  have he : pinned A R ρ = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx => h (by
    intro i hi j hj heq
    exact pinned_inj hx (hr hi) (hr hj)
      (((pinned_iff.mp hx).2 i hi).trans (heq.trans ((pinned_iff.mp hx).2 j hj).symm)))
  simp [mass,he]

end Triadic.Names
