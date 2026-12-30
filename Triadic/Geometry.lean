import Triadic.Models
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

/-!
Finite ordinary graph. An edge is a two-element finset. A rule's colour
distinguishes different completions by initial vertices.
-/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
abbrev Edge (V : Type) := Finset V
abbrev Graph (V : Type) := Finset (Edge V)
abbrev Choice (V : Type) := Finset V × ℕ
abbrev Trial (V : Type) := Edge V × Choice V
variable {V : Type}

def pts (G : Graph V) : Finset V := G.biUnion id

@[simp] theorem mem_pts {v : V} {G : Graph V} :
    v ∈ pts G ↔ ∃ e ∈ G, v ∈ e := by simp [pts]

theorem pts_mono {G H : Graph V} (sub : G ⊆ H) : pts G ⊆ pts H := by
  intro v hv
  obtain ⟨e,h,hv⟩ := mem_pts.mp hv
  exact mem_pts.mpr ⟨e,sub h,hv⟩

theorem pts_union (G H : Graph V) : pts (G ∪ H) = pts G ∪ pts H := by
  ext v
  simp only [mem_pts, mem_union]
  constructor
  · rintro ⟨e,he,hv⟩
    rcases he with h|h
    · exact .inl ⟨e,h,hv⟩
    · exact .inr ⟨e,h,hv⟩
  · rintro (⟨e,he,hv⟩|⟨e,he,hv⟩)
    · exact ⟨e,.inl he,hv⟩
    · exact ⟨e,.inr he,hv⟩


theorem pts_edge {e : Edge V} {G : Graph V} (h : e ∈ G) : e ⊆ pts G :=
  fun _ hv => mem_pts.mpr ⟨e,h,hv⟩

def links (e : Edge V) (W : Finset V) : Graph V :=
  (e ×ˢ W).image fun a => {a.1,a.2}

theorem mem_links {e W f : Finset V} :
    f ∈ links e W ↔ ∃ x ∈ e, ∃ w ∈ W, ({x,w} : Edge V) = f := by
  simp only [links,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨x,w,⟨hx,hw⟩,h⟩
    exact ⟨x,hx,w,hw,h⟩
  · rintro ⟨x,hx,w,hw,h⟩
    exact ⟨x,w,⟨hx,hw⟩,h⟩

theorem links_disjoint_pair {e W : Finset V} (hd : Disjoint e W)
    {x y u v : V} (hx : x ∈ e) (hv : v ∈ W) (eq : ({x,y} : Edge V) = {u,v}) :
    x = u ∧ y = v := by
  have h : x ≠ v := fun h => (disjoint_left.mp hd hx) (h.symm ▸ hv)
  have h₁ : x ∈ ({u,v} : Edge V) := by rw [← eq]; simp
  have h₂ : v ∈ ({x,y} : Edge V) := by rw [eq]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  exact ⟨h₁.resolve_right h,(h₂.resolve_left (Ne.symm h)).symm⟩

theorem links_card {e W : Finset V} (hd : Disjoint e W) :
    (links e W).card = e.card * W.card := by
  unfold links
  rw [card_image_iff.mpr,card_product]
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq h
  obtain ⟨h₁,h₂⟩ := links_disjoint_pair hd (mem_product.mp hp).1 (mem_product.mp hq).2 h
  exact Prod.ext h₁ h₂

theorem links_mono (e : Edge V) {W Z : Finset V} (h : W ⊆ Z) :
    links e W ⊆ links e Z := by
  intro f hf
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
  exact mem_links.mpr ⟨x,hx,w,h hw,rfl⟩

theorem links_pts {e : Edge V} {G : Graph V} (he : e ∈ G) (hs : e.card = 2) (W : Finset V) :
    pts (G ∪ links e W) = pts G ∪ W := by
  ext x
  rw [pts_union, mem_union, mem_union]
  constructor
  · rintro (h|h)
    · exact .inl h
    obtain ⟨f,hf,hx⟩ := mem_pts.mp h
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_links.mp hf
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact .inl (pts_edge he hu)
    · exact .inr hw
  · rintro (h|h)
    · exact .inl h
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < e.card)
    exact .inr (mem_pts.mpr ⟨{u,x},mem_links.mpr ⟨u,hu,x,h,rfl⟩,by simp⟩)

theorem links_fresh {e : Edge V} {G : Graph V} {W : Finset V}
    (h : Disjoint W (pts G)) : Disjoint G (links e W) := by
  apply disjoint_left.mpr
  intro f hf hh
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hh
  exact disjoint_left.mp h hw (pts_edge hf (by simp))

theorem links_size {e W : Finset V} (hd : Disjoint e W) {f : Edge V}
    (hf : f ∈ links e W) : f.card = 2 := by
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
  exact card_eq_two.mpr ⟨x,w,fun h => disjoint_left.mp hd hx (h.symm ▸ hw),rfl⟩

def Legal (A : Palette) (e : Edge V) (r : Choice V) : Prop :=
  e.card = 2 ∧ Disjoint e r.1 ∧ r.1.card ≤ A.k ∧ r.2 < A.colours r.1.card

def Sound (G : Graph V) := ∀ e ∈ G, e.card = 2

theorem spread_sound {A : Palette} {G : Graph V} (hg : Sound G)
    {e : Edge V} {r : Choice V} (hr : Legal A e r) : Sound (G ∪ links e r.1) := by
  intro f hf
  rcases mem_union.mp hf with h|h
  · exact hg f h
  · exact links_size hr.2.1 h

def allPairs (V : Type) [Fintype V] : Graph V := univ.powersetCard 2

@[simp] theorem mem_allPairs [Fintype V] {e : Edge V} : e ∈ allPairs V ↔ e.card = 2 := by
  simp [allPairs]

def groups (A : Palette) (e : Edge V) (Z : Finset V) (j : ℕ) : Finset (Choice V) :=
  ((Z \ e).powersetCard j) ×ˢ range (A.colours j)

def menu (A : Palette) (e : Edge V) (Z : Finset V) : Finset (Choice V) :=
  (Icc 0 A.k).biUnion (groups A e Z)

theorem mem_groups {A : Palette} {e Z : Finset V} {r : Choice V} {j : ℕ} :
    r ∈ groups A e Z j ↔ (r.1 ⊆ Z \ e ∧ r.1.card = j) ∧ r.2 < A.colours j := by
  simp [groups,mem_powersetCard]

theorem groups_disjoint (A : Palette) (e Z : Finset V) :
    (↑(Icc 0 A.k) : Set ℕ).PairwiseDisjoint (groups A e Z) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro r hi hj
  exact h ((mem_groups.mp hi).1.2.symm.trans (mem_groups.mp hj).1.2)

theorem mem_menu {A : Palette} {e Z : Finset V} (hs : e.card = 2) {r : Choice V} :
    r ∈ menu A e Z ↔ Legal A e r ∧ r.1 ⊆ Z := by
  simp only [menu,mem_biUnion,mem_groups,mem_Icc]
  constructor
  · rintro ⟨j,⟨_,hj⟩,⟨h,rfl⟩,hcol⟩
    exact ⟨⟨hs,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (h hy)).2 hx),hj,hcol⟩,
      fun _ hy => (mem_sdiff.mp (h hy)).1⟩
  · rintro ⟨⟨_,hd,hj,hc⟩,hz⟩
    exact ⟨_,⟨Nat.zero_le _,hj⟩,⟨fun _ hy =>
      mem_sdiff.mpr ⟨hz hy,fun hx => disjoint_left.mp hd hx hy⟩,rfl⟩,hc⟩

end Triadic
