import Triadic.LeafSwap

/-! # Nonempty parts of a page -/
noncomputable section
open Finset Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} {A g h : SetOf} {B : Edges} {u v a b : ℕ}

def spokes (g : SetOf) (a : ℕ) : Edges := g.image (fun r => {r,a})
def leg (g : SetOf) (K : Edge V → ℝ) (x : Map V) (z : V) :=
  ∏ r ∈ g, K (duo (x r) z)

def parts (u v : ℕ) : Edges := {{u},{v},{u,v}}
def coeff (g : SetOf) (x : ℝ) := if g.card = 1 then x else 1

theorem in_parts (hg : g ∈ parts u v) : g = {u} ∨ g = {v} ∨ g = {u,v} := by
  simpa [parts] using hg

theorem part_sub (hg : g ∈ parts u v) : g ⊆ ({u,v} : SetOf) := by
  rcases in_parts hg with rfl|rfl|rfl <;> simp

theorem part_ne (hg : g ∈ parts u v) : g.Nonempty := by
  rcases in_parts hg with rfl|rfl|rfl <;> simp

theorem spokes_page (u v a : ℕ) : spokes {u,v} a = page u v a := by
  simp [spokes,page]

theorem spokes_left (u a : ℕ) : spokes {u} a = {{u,a}} := by simp [spokes]
theorem spokes_sub (hg : g ∈ parts u v) (a : ℕ) : spokes g a ⊆ page u v a := by
  rw [← spokes_page]
  exact image_subset_image (part_sub hg)

theorem spokes_inj (ha : a ∉ g) : Set.InjOn (fun r => ({r,a} : Edge ℕ)) (↑g) := by
  intro x hx y _ h
  exact by_contra fun he => page_ne he (touch hx ha) h

theorem spokes_card (ha : a ∉ g) : (spokes g a).card = g.card := card_image_of_injOn (spokes_inj ha)

theorem spokes_pts (hg : g.Nonempty) (a : ℕ) : pts (spokes g a) = insert a g := by
  ext b
  simp only [mem_pts,spokes,exists_mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl|h⟩
    · exact .inr hx
    exact .inl h
  rintro (rfl|hb)
  · obtain ⟨x,hx⟩ := hg
    exact ⟨x,hx,.inr rfl⟩
  exact ⟨b,hb,.inl rfl⟩

theorem word_spokes (ha : a ∉ g) (K : Edge V → ℝ) (x : Map V) :
    word (spokes g a) (fun _ => K) x = leg g K x (x a) := by
  rw [word,spokes,prod_image (spokes_inj ha)]
  exact prod_congr rfl fun r _ => by rw [edge_duo]

theorem leg_local (hg : g ⊆ A) (K : Edge V → ℝ) (z : V) :
    Local A (fun x => leg g K x z) :=
  fun _ _ he => prod_congr rfl fun _ hr => by rw [he _ (hg hr)]

theorem leg_one (r : ℕ) (K : Edge V → ℝ) (x : Map V) (z : V) :
    leg {r} K x z = K (duo (x r) z) := by simp [leg]

theorem leg_full (huv : u ≠ v) (K : Edge V → ℝ) (x : Map V) (z : V) :
    leg {u,v} K x z = path K (x u) (x v) z := by simp [leg,path,huv]

theorem parts_sum (huv : u ≠ v) (t : ℝ) (K : Edge V → ℝ) (x : Map V) (z : V) :
    (∑ g ∈ parts u v, coeff g t * leg g K x z) =
      (t + K (duo (x u) z))*(t + K (duo (x v) z)) - t^2 := by
  have h₁ : ({u} : SetOf) ∉ ({{v},{u,v}} : Edges) := by
    simp only [mem_insert,mem_singleton]
    rintro (he|he)
    · exact huv (singleton_inj.mp he)
    exact (by simp [huv.symm] : v ∉ ({u} : SetOf)) (by rw [he];simp)
  have h₂ : ({v} : SetOf) ∉ ({{u,v}} : Edges) := by
    intro he
    exact (by simp [huv] : u ∉ ({v} : SetOf)) (by rw [mem_singleton.mp he];simp)
  rw [parts,sum_insert h₁,sum_insert h₂,sum_singleton,leg_one,leg_one,leg_full huv]
  simp [coeff,card_pair huv,path]
  ring

end Triadic.Names
