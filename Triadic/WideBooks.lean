import Triadic.WideCollisions

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Names
variable {B : Edges} {u v a : ℕ}

theorem stays_missing (he : ({u,v} : Edge ℕ) ∉ B) (hua : u ≠ a) (hva : v ≠ a) :
    ({u,v} : Edge ℕ) ∉ B ∪ page u v a := by
  intro h
  have ha := (mem_page ((mem_union.mp h).resolve_left he) hua).1
  exact hva ha

end Triadic.Names
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R S : SetOf} {B P U : Edges}
  {n u v a : ℕ} {d : ℤ} {φ : Factor s} {m : Ink s}

theorem wide_fresh (h : l.WideLaw J (U.erase {u,v})) (hn : n ≤ 8)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (fresh A (fun i => s.Z i (j i)) u v) ∧
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (freshTwo A (fun i => s.Z i (j i)) u v) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  obtain ⟨b,hb⟩ := (insert a A).exists_not_mem
  have hu := H.left he
  have hv := H.right he
  have huv := distinct H.sound he
  have hd := (pts_mono (erase_subset ({u,v} : Edge ℕ) B)).trans H.active
  have hf := fun i => (hw.dep i).mono H.sa
  have H₁ := H.replace he ha
  have H₂ := H₁.push (mem_insert_of_mem hu) (mem_insert_of_mem hv) huv hb (H.roots he)
  have hx := hm.sub (erase_subset _ _) (not_mem_erase ({u,v} : Edge ℕ) B)
  have h₁ := hx.push (sound_sub H.sound (erase_subset _ _))
    (not_mem_erase ({u,v} : Edge ℕ) B) (a := a) (fun hi => ha (hd hi)) hj
  have h₂ := h₁.push H₁.sound
    (stays_missing (not_mem_erase _ _) (touch hu ha) (touch hv ha))
    (a := b) (fun hi => hb (H₁.active hi)) hj
  exact ⟨Pairing.fresh ha H.base hu hv huv hd hf (h hn H₁ hw h₁ ρ),
    Pairing.freshTwo ha hb H.base hu hv huv hd hf (h hn H₂ hw h₂ ρ)⟩

theorem wide_books (h : l.WideLaw J (U.erase {u,v})) (hs : l.Readable J) (hn : n ≤ 8)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (ho : OpenPages R (P ∪ B) u v) (hj : l.Below j J)
    (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (firstPage (fun i => s.Z i (j i)) u v) ∧
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (bothPages (fun i => s.Z i (j i)) u v) := by
  obtain ⟨h₁,h₂⟩ := wide_fresh h hn H hw hm he hj ρ
  have hk := hs.majorZ hj
  constructor
  · refine Pairing.first (H.left he) (H.right he) h₁ ?_
    intro a ha
    obtain ⟨f,hf,hfo⟩ := ho a (mem_sdiff.mp ha).2
    exact wide_old h hs hn H hw hm he (mem_sdiff.mp ha).1 hf hfo (marked_on hk hf) ρ
  refine Pairing.both (H.left he) (H.right he) h₂ ?_
    (fun _ ha _ hb => old_two h hs hn H hw hm he ho hk ha hb ρ)
  intro a ha
  obtain ⟨f,hf,hfo⟩ := ho a (mem_sdiff.mp ha).2
  apply wide_old h hs hn H hw hm he (mem_sdiff.mp ha).1 hf hfo
  exact (marked_on hk hf).times (hk.firstPage hs (by simp) (by simp) (distinct H.sound he))

end Triadic.Fine.Cut
