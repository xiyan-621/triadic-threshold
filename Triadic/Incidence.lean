import Triadic.SignedTest

/-! Rooted signed patterns with at most two charges per free vertex. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {U V D E J Ω : Type} {A : Finset U} {B D₀ : Finset D}
  {f : Ω → U → V} {g : Ω → D → E} {w : D → U} {m : ℕ}

def Carries (A : Finset U) (B : Finset D) (f : Ω → U → V) (g : Ω → D → E)
    (a : U) (b : D) :=
  ∀ x y, ∀ c ∈ B, g x b = g y c → f x a ∈ A.image (f y)

structure Pattern (A : Finset U) (B D₀ : Finset D) (f : Ω → U → V) (g : Ω → D → E)
    (w : D → U) : Prop where
  record : encoded A f
  simple : ∀ x, Set.InjOn (g x) B
  covered : ∀ a ∈ A, ∃ b ∈ B, Carries A B f g a b
  subset : D₀ ⊆ B
  map : ∀ b ∈ D₀, w b ∈ A
  carry : ∀ b ∈ D₀, Carries A B f g (w b) b
  cap : ∀ a ∈ A, freq D₀ w a ≤ 2

theorem Carries.multiplicity {a : U} {b : D} (h : Carries A B f g a b)
    (hs : ∀ x, Set.InjOn (g x) B) (x : Fin m → Ω) (i : Fin m) :
    freq (copies m B) (labels g x) (g (x i) b) ≤
    freq (copies m A) (labels f x) (f (x i) a) := by
  let T := (copies m B).filter fun u => labels g x u = g (x i) b
  let S := (copies m A).filter fun u => labels f x u = f (x i) a
  have hi : Set.InjOn Prod.fst (↑T : Set (Fin m × D)) := by
    rintro ⟨i,b⟩ hb ⟨j,c⟩ hc eq
    change i = j at eq
    subst j
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    exact Prod.ext rfl (hs (x i) (mem_product.mp hb).2 (mem_product.mp hc).2
      (hb'.trans hc'.symm))
  have him : T.image Prod.fst ⊆ S.image Prod.fst := by
    intro j hj
    obtain ⟨⟨k,c⟩,hc,rfl⟩ := mem_image.mp hj
    obtain ⟨ht,he⟩ := mem_filter.mp hc
    obtain ⟨d,hd,hd'⟩ := mem_image.mp
      (h (x i) (x k) c (mem_product.mp ht).2 he.symm)
    exact mem_image.mpr ⟨(k,d),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hd⟩,hd'⟩,rfl⟩
  exact (card_image_iff.mpr hi).ge.trans ((card_le_card him).trans card_image_le)

def occ (B : Finset D) (g : D → U) (i : U) :=
  B.filter fun j => g j = i

theorem occ_iff {b : D} {a : U} : b ∈ occ B w a ↔ b ∈ B ∧ w b = a := mem_filter

theorem copied_capacity (m : ℕ) (w : D → U) (D₀ : Finset D) (i : Fin m) (a : U) :
    freq (copies m D₀) (fun b => (b.1,w b.2)) (i,a) ≤ freq D₀ w a := by
  change (occ (copies m D₀) (fun b => (b.1,w b.2)) (i,a)).card ≤ (occ D₀ w a).card
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro b hb
    obtain ⟨hb,hd⟩ := occ_iff.mp hb
    exact occ_iff.mpr ⟨(mem_product.mp hb).2,(Prod.mk.inj hd).2⟩
  · intro b hb c hc h
    exact Prod.ext (((Prod.mk.inj (occ_iff.mp hb).2).1).trans
      (Prod.mk.inj (occ_iff.mp hc).2).1.symm) h

theorem Pattern.matched (h : Pattern A B D₀ f g w) (m : ℕ) :
    Matched m D₀.card A B f g := by
  intro x hx
  rw [← copies_card m D₀,← copies_card m A]
  apply multiplicity_bound (w := fun b : Fin m × D => (b.1,w b.2))
    (product_subset_product (Subset.refl _) h.subset)
  · intro b hb
    exact mem_product.mpr ⟨mem_univ _,h.map _ (mem_product.mp hb).2⟩
  · rintro ⟨i,a⟩ ha
    exact (copied_capacity m w D₀ i a).trans (h.cap a (mem_product.mp ha).2)
  · rintro ⟨i,a⟩ ha
    obtain ⟨b,hb,hh⟩ := h.covered a (mem_product.mp ha).2
    have hp := freq_pos (mem_image_of_mem (labels g x)
      (show (i,b) ∈ copies m B from mem_product.mpr ⟨mem_univ _,hb⟩))
    have hn := hx (labels g x (i,b))
    exact le_trans (show 2 ≤ freq (copies m B) (labels g x) (labels g x (i,b)) by omega)
      (hh.multiplicity h.simple x i)
  · rintro ⟨i,b⟩ hb
    exact (h.carry b (mem_product.mp hb).2).multiplicity h.simple x i

end Triadic.Corners
