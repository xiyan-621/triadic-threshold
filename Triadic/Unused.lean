import Triadic.Integrate

/-! # Conditioning on all but one named vertex -/
noncomputable section
open Finset Real Filter Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]
  {A R U : SetOf} {ρ x y : Map V} {f g : Map V → ℝ} {a : ℕ} {z : V}

def unused (A : SetOf) (x : Map V) : Finset V := univ \ A.image x

omit [Nonempty V] in
theorem mem_unused : z ∈ unused A x ↔ ∀ j ∈ A, z ≠ x j := by
  simp [unused,ne_comm]

theorem card_unused (hx : x ∈ pinned A R ρ) :
    (unused A x).card = Fintype.card V - A.card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (A.image x))
  rw [card_univ,card_image_of_injOn (pinned_inj hx)] at h
  unfold unused
  omega

theorem card_unused_real (hx : x ∈ pinned A R ρ) :
    ((unused A x).card:ℝ) = Fintype.card V - (A.card:ℝ) := by
  have h := card_sdiff_add_card_eq_card (subset_univ (A.image x))
  rw [card_univ,card_image_of_injOn (pinned_inj hx)] at h
  rw [unused,eq_sub_iff_add_eq,← Nat.cast_add,h]

theorem fix_pin (ha : a ∉ A) (hx : x ∈ pinned A R ρ) (hz : z ∈ unused A x) :
    update x a z ∈ pinned (insert a A) A x := by
  have he (i) (hi : i ∈ A) : update x a z i = x i :=
    update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
  refine pinned_iff.mpr ⟨inj_iff.mpr ⟨assignment_iff.mpr ?_,?_⟩,he⟩
  · intro i hi
    rw [mem_insert,not_or] at hi
    rw [update_of_ne hi.1]
    exact assignment_iff.mp (pinned_ass hx) i hi.2
  intro i hi j hj h
  rcases mem_insert.mp hi with h₁|hi₁ <;> rcases mem_insert.mp hj with h₂|hj₁ <;> try subst i
  all_goals try subst j
  · rfl
  · rw [update_self,he _ hj₁] at h
    exact ((mem_unused.mp hz _ hj₁) h).elim
  · rw [update_self,he _ hi₁] at h
    exact ((mem_unused.mp hz _ hi₁) h.symm).elim
  rw [he _ hi₁,he _ hj₁] at h
  exact pinned_inj hx hi₁ hj₁ h

theorem mass_new (ha : a ∉ A) (hx : x ∈ pinned A R ρ) (f : Map V → ℝ) :
    mass (insert a A) A x f =
      (∑ z ∈ unused A x, f (update x a z)) / Fintype.card V := by
  rw [mass,insert_sdiff_of_not_mem _ ha,sdiff_self,show (⊥ : SetOf) = ∅ by rfl,card_insert_of_not_mem (not_mem_empty _),card_empty,zero_add,pow_one]
  congr 1
  symm
  apply sum_bij (fun z _ => update x a z) (fun _ hz => fix_pin ha hx hz) _ _ (fun _ _ => rfl)
  · intro z _ w _ h
    simpa using congrFun h a
  intro y hy
  have he := (pinned_iff.mp hy).2
  have hz : y a ∈ unused A x := by
    refine mem_unused.mpr fun j hj h => ha ?_
    have heq := pinned_inj hy (mem_insert_self a A) (mem_insert_of_mem hj)
      (h.trans (he _ hj).symm)
    exact heq.symm ▸ hj
  refine ⟨y a,hz,assign_ext (pinned_ass (fix_pin ha hx hz)) (pinned_ass hy) ?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact update_self _ _ _
  dsimp only
  rw [update_of_ne (ne_of_mem_of_not_mem hi ha),he _ hi]

theorem integrate_new (ha : a ∉ A) (hr : R ⊆ A) (ρ : Map V) (f : Map V → ℝ) :
    mass (insert a A) R ρ f =
      mass A R ρ (fun x => (∑ z ∈ unused A x, f (update x a z)) / Fintype.card V) := by
  rw [disintegrate hr (subset_insert _ _)]
  exact mass_congr fun _ hx => mass_new ha hx f

theorem split_unused (hx : x ∈ pinned A R ρ) (f : V → ℝ) :
    (∑ z, f z) = (∑ z ∈ unused A x, f z) + ∑ a ∈ A, f (x a) := by
  rw [← sum_image (pinned_inj hx),unused,sum_sdiff (subset_univ _)]

end Triadic.Names
