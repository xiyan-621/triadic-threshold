import Triadic.WideLaw

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R S : SetOf} {B P U D : Edges}
  {n u v a b : ℕ} {d : ℤ} {φ : Factor s} {m : Ink s} {K : Kernel s}
  {e f : Edge ℕ}

theorem marked_in {S : SetOf} (hp : f ∈ page u v a) :
    pts {f} ⊆ S ∪ ({u,v,a} : SetOf) := by
  rw [show pts {f} = f by ext;simp]
  exact (in_page hp).trans subset_union_right

theorem marked_on (h : l.Major J K) (hp : f ∈ page u v a) :
    l.Weight J (S ∪ {u,v,a}) {f} (-4) (strip K u v a) :=
  h.strip_mark (by simp) (by simp) (by simp) hp

theorem old_distinct (hs : l.Readable J) (hn : n ≤ 8)
    (H : Support A ∅ S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (ho : OpenPages ∅ (P ∪ B) u v) (hk : l.Major J K)
    (ha : a ∈ A \ {u,v}) (hb : b ∈ A \ {u,v}) (hab : a ≠ b) (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A ∅ ρ (mix φ (B.erase {u,v}) m)
      (fun i x => strip K u v a i x * strip K u v b i x) := by
  obtain ⟨ha₁,ha₂⟩ := mem_sdiff.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_sdiff.mp hb
  obtain ⟨f,hf,hf',_⟩ := ho a ha₂
  obtain ⟨g,hg,hg',_⟩ := ho b hb₂
  have hfg : f ≠ g := fun h => disjoint_left.mp (pages_disjoint ha₂ hab) hf (h.symm ▸ hg)
  have h₁ := hk.strip_mark (H.left he) (H.right he) ha₁ hf
  have h₂ := hk.strip_mark (H.left he) (H.right he) hb₁ hg
  have h₃ := h₁.mul h₂ (disjoint_singleton_right.mpr (by simpa using hfg.symm))
  have hd : Disjoint ({f} ∪ {g}) (P ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr hf',disjoint_singleton_left.mpr hg'⟩
  have h₄ := (hw.widen H.pins H.sa).mul h₃ (hd.symm.mono_left subset_union_left)
  have hp : pts (P ∪ ({f} ∪ {g})) ⊆ A := by
    simp only [on_union,show pts {f} = f by ext;simp,show pts {g} = g by ext;simp]
    exact union_subset (H.pins.trans H.sa) (union_subset
      ((pts_edge hf).trans (page_in (H.left he) (H.right he) ha₁))
      ((pts_edge hg).trans (page_in (H.left he) (H.right he) hb₁)))
  have h₅ := hm.sub (erase_subset _ _) (not_mem_erase ({u,v} : Edge ℕ) B)
  apply Pairing.move
  exact (integral_basic hs H.base Subset.rfl hp ((pts_mono (erase_subset _ _)).trans H.active)
    ((disjoint_union_left.mpr ⟨H.dis,hd.mono_right subset_union_right⟩).mono_right
      (erase_subset _ _)) (.inl rfl) h₄ (h₅.major hs) ρ).up (by omega)

theorem old_two (h : l.WideLaw J (U.erase {u,v})) (hs : l.Readable J) (hn : n ≤ 8)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (ho : OpenPages R (P ∪ B) u v) (hk : l.Major J K)
    (ha : a ∈ A \ {u,v}) (hb : b ∈ A \ {u,v}) (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (fun i x => strip K u v a i x * strip K u v b i x) := by
  obtain ⟨f,hf,hfo⟩ := ho a (mem_sdiff.mp ha).2
  by_cases hab : a = b
  · subst b
    apply wide_old h hs hn H hw hm he (mem_sdiff.mp ha).1 hf hfo
    exact (marked_on hk hf).times (hk.strip_bound (by simp) (by simp) (by simp))
  rcases H.room with rfl|hh
  · exact old_distinct hs hn H hw hm he ho hk ha hb hab ρ
  have ha' := (mem_sdiff.mp ha).1
  have hf' := hk.strip_mark (H.left he) (H.right he) ha' hf
  have hg := hf'.times (hk.strip_bound (H.left he) (H.right he) (mem_sdiff.mp hb).1)
  have ht := (hw.widen H.pins H.sa).mul hg
    (disjoint_singleton_right.mpr (fun h => hfo.1 (mem_union_left B h)))
  have hp : pts (P ∪ {f}) ⊆ A := by
    rw [on_union,show pts {f} = f by ext;simp]
    exact union_subset (H.pins.trans H.sa)
      ((pts_edge hf).trans (page_in (H.left he) (H.right he) ha'))
  have hd : Disjoint (P ∪ {f}) (B.erase {u,v}) :=
    (disjoint_union_left.mpr ⟨H.dis,disjoint_singleton_left.mpr
      (fun h => hfo.1 (mem_union_right P h))⟩).mono_right (erase_subset _ _)
  apply Pairing.move
  have h₁ := hm.sub (erase_subset _ _) (not_mem_erase ({u,v} : Edge ℕ) B)
  exact (integral_basic hs H.base Subset.rfl hp ((pts_mono (erase_subset _ _)).trans H.active)
    hd (H.one_chord _ hfo) ht (h₁.major hs) ρ).up (by have := hh.2;omega)

end Triadic.Fine.Cut
