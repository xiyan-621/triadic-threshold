import Triadic.Constants

/-!
# Returning to actual books
A book includes its *particular* set of universal vertices, as well as its
ordinary vertices and spine. We prove a bijection of trials and equality
of the corresponding product laws, before comparing synchronous rounds.
-/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {k j : ℕ} {V : Type}

theorem avg_image {α β : Type} [DecidableEq β] (g : α → β) (hg : Function.Injective g)
    (I : Finset α) (p : ℝ) (f : Finset β → ℝ) :
    avg (I.image g) p f = avg I p (fun S => f (S.image g)) := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i I hi ih =>
    have hj : g i ∉ I.image g := by simpa [hg.eq_iff] using hi
    have eq : avg (insert (g i) (I.image g)) p f =
        (1-p) * avg (I.image g) p f + p * avg (I.image g) p (fun S => f (insert (g i) S)) := by
      refine Eq.trans ?_ ((avg_insert hj p f).trans ?_)
      · congr 4; exact Subsingleton.elim _ _
      · congr 2
        congr 1
        funext S
        congr 3
        exact Subsingleton.elim _ _
    rw [image_insert,eq,avg_insert hi,ih,ih]
    simp only [image_insert]

def hubSets (k j : ℕ) := (univ : Finset (Fin k)).powersetCard (k-j)

theorem hub_count (hj : j ≤ k) : (hubSets k j).card = k.choose j := by
  simp [hubSets,Nat.choose_symm hj]

def hubId (hj : j ≤ k) : {H // H ∈ hubSets k j} ≃ Fin (k.choose j) :=
  equivFinOfCardEq (hub_count hj)

/-- Spines use ordinary vertices V. The last field consists of actual hubs,
labelled by Fin k. All spine-to-hub edges are present from time zero. -/
abbrev Book (V : Type) (k : ℕ) :=
  {b : Edge V × Finset V × Finset (Fin k) //
    b.1.card = 2 ∧ Disjoint b.1 b.2.1 ∧ b.2.1.card ≤ k ∧ b.2.2 ∈ hubSets k b.2.1.card}

namespace Book

def code (b : Book V k) : Trial V :=
  (b.val.1,b.val.2.1,(hubId b.property.2.2.1 ⟨b.val.2.2,b.property.2.2.2⟩).val)

theorem page_count (b : Book V k) : b.val.2.1.card+b.val.2.2.card = k := by
  rw [(mem_powersetCard.mp b.property.2.2.2).2,Nat.add_sub_of_le b.property.2.2.1]

theorem code_inj : Function.Injective (code (k := k) (V := V)) := by
  rintro ⟨⟨e,W,H⟩,he,hd,hj,hH⟩ ⟨⟨e',W',H'⟩,he',hd',hj',hH'⟩ h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  have eq : H = H' :=
    congrArg Subtype.val ((hubId hj).injective (Fin.ext h))
  subst H'
  rfl

theorem code_legal (b : Book V k) (hk : 1 ≤ k) :
    Legal (full k hk) b.code.1 b.code.2 :=
  ⟨b.property.1,b.property.2.1,b.property.2.2.1,
    (hubId b.property.2.2.1 ⟨b.val.2.2,b.property.2.2.2⟩).isLt⟩

theorem code_image [Fintype V] (hk : 1 ≤ k) :
    (univ : Finset (Book V k)).image code = coords V (full k hk) := by
  ext ⟨e,W,a⟩
  rw [mem_image,mem_coords]
  constructor
  · rintro ⟨b,_,hb⟩
    have h := code_legal b hk
    rw [hb] at h
    exact h
  · rintro ⟨he,hd,hj,ha⟩
    obtain ⟨⟨H,hH⟩,heq⟩ := (hubId hj).surjective ⟨a,ha⟩
    refine ⟨⟨(e,W,H),he,hd,hj,hH⟩,mem_univ _,?_⟩
    exact congrArg (fun i : Fin (k.choose W.card) => (e,W,i.val)) heq

end Book
end Triadic
