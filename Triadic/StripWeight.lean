import Triadic.PageSplit

/-! # A path through an old name costs an inverse square root of N -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A : SetOf}
  {K : Kernel s} {u v a : ℕ} {f : Edge ℕ}

theorem strip_local (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) (i : ℕ) :
    Local A (strip K u v a i) := by
  intro x y h
  unfold strip piece
  rw [h _ hu,h _ hv,h _ ha]

theorem Major.strip_bound (h : l.Major J K) (hu : u ∈ A) (hv : v ∈ A)
    (ha : a ∈ A) : l.Weight J A ∅ 0 (strip K u v a) := by
  refine Weight.scalar (strip_local hu hv ha) fun x _ => Rate.of_const 4 ?_
  filter_upwards [h.uniform] with i hi
  rw [strip,piece,path,s.card,abs_div,abs_mul,abs_of_pos (pow_pos (s.positive i) 4),
    div_le_iff₀ (pow_pos (s.positive i) 4)]
  exact (mul_le_mul (hi _) (hi _) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem Major.strip_left (h : l.Major J K) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) :
    l.Weight J A {{u,a}} (-4) (strip K u v a) := by
  have hc : l.O (-4) (fun i => 2/s.t i^2) := (Rate.const 2).div_t 2
  refine ⟨strip_local hu hv ha,_,hc,?_⟩
  filter_upwards [h.uniform,h] with i hi hj
  have ht := s.positive i
  refine ⟨by positivity,fun x _ => ?_⟩
  rw [strip,piece,path,s.card,abs_div,abs_mul,abs_of_pos (pow_pos ht 4),word,prod_singleton,
    edge_duo,div_le_iff₀ (pow_pos ht 4)]
  refine (mul_le_mul (hj _) (hi _) (abs_nonneg _) ((abs_nonneg _).trans (hj _))).trans ?_
  unfold Tower.vault
  exact le_of_eq (by field_simp;ring)

theorem Major.strip_mark (h : l.Major J K) (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A)
    (hf : f ∈ page u v a) : l.Weight J A {f} (-4) (strip K u v a) := by
  simp only [page,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact h.strip_left hu hv ha
  exact (h.strip_left hv hu ha).of_eq (fun i x => by unfold strip piece path;rw [mul_comm])

theorem Major.firstPage (h : l.Major J K) (hs : l.Readable J) (hu : u ∈ A) (hv : v ∈ A)
    (hne : u ≠ v) : l.Weight J A ∅ 0 (Fine.firstPage K u v) := by
  refine Weight.scalar (fun i => Local.eval hu hv (cone (K i))) fun x hx => ?_
  exact h.cone_bound (x := fun i => x i u) (y := fun i => x i v) hs
    (hx.mono fun i hi he => hne ((inj_iff.mp hi).2 hu hv he))

end Triadic.Fine.Cut
