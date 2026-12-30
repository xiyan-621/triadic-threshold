import Triadic.Bernoulli

/-! Forest certificates and the stronger, rooted form of strict balance. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
abbrev Cert (V : Type) := Finset (Trial V)
variable {V : Type} {A : Palette}

def Obtained (A : Palette) (ω : Set (Trial V)) (e : Edge V) : Prop :=
  ∃ t, e ∈ round A ω t

theorem Obtained.grow {ω : Set (Trial V)} {e : Edge V} {r : Choice V}
    (hl : Legal A e r) (he : (e,r) ∈ ω) (h : ∀ f ∈ links e r.1, Obtained A ω f) :
    Obtained A ω e := by
  have aux : ∀ f : Edge V, ∃ n, f ∈ links e r.1 → f ∈ round A ω n := by
    intro f
    by_cases hf : f ∈ links e r.1
    · obtain ⟨t,ht⟩ := h f hf
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun ht => False.elim (hf ht)⟩
  choose t ht using aux
  exact ⟨(links e r.1).sup t + 1,r,hl,he,fun f hf =>
    round_mono A ω (le_sup (f := t) hf) (ht f hf)⟩

theorem Obtained.mono {ω ω' : Set (Trial V)} {e : Edge V}
    (h : Obtained A ω e) (h' : ω ⊆ ω') : Obtained A ω' e := by
  suffices ∀ n, round A ω n ⊆ round A ω' n from
    let ⟨t,ht⟩ := h; ⟨t,this t ht⟩
  intro n
  induction n with
  | zero => exact Set.empty_subset _
  | succ _ ih =>
    rintro g ⟨r,hr,hw,hg⟩
    exact ⟨r,hr,h' hw,fun f hf => ih (hg f hf)⟩

def support (T : Cert V) := T.biUnion fun t => t.1 ∪ t.2.1
def targets (T : Cert V) := T.image Prod.fst

theorem support_mono {S T : Cert V} (h : S ⊆ T) : support S ⊆ support T := by
  intro x hx
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨t,h ht,hx⟩

theorem targets_mono {S T : Cert V} (h : S ⊆ T) : targets S ⊆ targets T :=
  image_mono _ h

theorem in_support {e : Edge V} {T : Cert V} (h : e ∈ targets T) : e ⊆ support T := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  intro x hx
  exact mem_biUnion.mpr ⟨t,ht,mem_union_left _ hx⟩

theorem insert_support (e : Edge V) (r : Choice V) (T : Cert V) :
    support (insert (e,r) T) = (e ∪ r.1) ∪ support T := by
  simp [support]

@[simp] theorem insert_targets (e : Edge V) (r : Choice V) (T : Cert V) :
    targets (insert (e,r) T) = insert e (targets T) := by simp [targets]

def allowance (B : Finset V) (G : Graph V) (T : Cert V) :=
  (G ∩ targets T).card + 2*(support T \ B).card

structure Balanced (B : Finset V) (G : Graph V) (R : Cert V) : Prop where
  all : R.card = G.card + 2*(support R \ B).card
  bound : ∀ T ⊆ R, T.card ≤ allowance B G T
  touches : ∀ T ⊆ R, T.card = allowance B G T → T.Nonempty → ∃ e ∈ G, e ⊆ support T
  total : ∀ T ⊆ R, T.card = allowance B G T → G ⊆ targets T → T = R

structure Forest (A : Palette) (B : Finset V) (G : Graph V) (R : Cert V)
    : Prop extends Balanced B G R where
  valid : ∀ t ∈ R, Legal A t.1 t.2
  sufficient : ∀ ω : Set (Trial V), ↑R ⊆ ω → ∀ e ∈ G, Obtained A ω e
  covers : G ⊆ targets R
  fixed : ∀ e ∈ targets R, e ⊆ B → e ∈ G
  avoid : ∀ E : Edge V, E.card = 2 → E ⊆ B → E ∉ G →
    ∀ x ∉ B, ¬ links E {x} ⊆ targets R

theorem forest_empty (A : Palette) (B : Finset V) : Forest A B ∅ ∅ := by
  constructor
  · constructor <;> simp [support,allowance,targets]
  all_goals simp [targets,links]
  intro E hc _ _ _ he
  simp [he] at hc

def nextG (G : Graph V) (e : Edge V) (W : Finset V) := G.erase e ∪ links e W

structure Expansion (A : Palette) (B : Finset V) (G : Graph V)
    (e : Edge V) (r : Choice V) : Prop where
  root : e ∈ G
  legal : Legal A e r
  vertices : pts G ⊆ B
  fresh : Disjoint B r.1

namespace Expansion
variable {G : Graph V} {B : Finset V} {e : Edge V} {r : Choice V} {R : Cert V}

theorem spine (h : Expansion A B G e r) : e ⊆ B := (pts_edge h.root).trans h.vertices

theorem freshLinks (h : Expansion A B G e r) : Disjoint G (links e r.1) :=
  links_fresh (h.fresh.symm.mono_right h.vertices)

theorem not_next (h : Expansion A B G e r) : e ∉ nextG G e r.1 := by
  simp [nextG,disjoint_left.mp h.freshLinks h.root]

theorem next_count (h : Expansion A B G e r) :
    (nextG G e r.1).card + 1 = G.card + 2*r.1.card := by
  unfold nextG
  rw [card_union_of_disjoint (h.freshLinks.mono_left (erase_subset _ _)),
      links_card h.legal.2.1, h.legal.1, card_erase_of_mem h.root]
  have := card_pos.mpr ⟨e,h.root⟩
  omega

theorem prior (h : Expansion A B G e r) (F : Forest A (B ∪ r.1) (nextG G e r.1) R) :
    e ∉ targets R :=
  fun H => h.not_next (F.fixed e H (h.spine.trans subset_union_left))

theorem fresh_not_mem (h : Expansion A B G e r) (F : Forest A (B ∪ r.1) (nextG G e r.1) R) :
    (e,r) ∉ R := fun H => h.prior F (mem_image.mpr ⟨_,H,rfl⟩)

end Expansion
end Triadic
