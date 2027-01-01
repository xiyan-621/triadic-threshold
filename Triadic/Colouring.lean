import Triadic.OldPage

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

def writeOn {s : Tower} (m : Ink s) (D : Edges) (K : Kernel s) : Ink s :=
  fun i e => if e ∈ D then K i else m i e

variable {s : Tower} {A R S : SetOf} {B P D U : Edges}
  {m : Ink s} {K : Kernel s} {u v a : ℕ} {e : Edge ℕ}

theorem write_value (hd : Disjoint B D) (i : ℕ) (x : Map (s.V i)) :
    word (B ∪ D) (writeOn m D K i) x =
      word B (m i) x * word D (fun _ => K i) x := by
  rw [word_union hd,word_eq (B := B) (m := writeOn m D K i) (n := m i)
    (fun _ he => if_neg (disjoint_left.mp hd he)),
    word_eq (B := D) (m := writeOn m D K i) (n := fun _ => K i)
      (fun _ he => if_pos he)]

theorem write_one (he : e ∉ B) (i : ℕ) (x : Map (s.V i)) :
    word (insert e B) (writeOn m {e} K i) x = word B (m i) x * K i (edge x e) := by
  rw [show insert e B = B ∪ {e} by ext;simp;tauto,write_value (disjoint_singleton_right.mpr he)]
  simp [word]

theorem write_page (huv : u ≠ v) (hua : u ≠ a) (ha : a ∉ pts B)
    (i : ℕ) (x : Map (s.V i)) :
    word (B ∪ page u v a) (writeOn m (page u v a) K i) x =
      word B (m i) x * path (K i) (x u) (x v) (x a) := by
  rw [write_value (page_free ha),word_page huv hua]

namespace Cut
variable {l : Cut s} {j J : ℕ → ℕ}

def Coloured (l : Cut s) (J : ℕ → ℕ) (B U : Edges) (m : Ink s) :=
  ∀ e ∈ B, l.ObservedZ J m e ∨ (e ∈ U ∧ Loose B e ∧ l.ObservedX J m e)

theorem Coloured.major (h : l.Coloured J B U m) (hs : l.Readable J) :
    l.MajorOn J B m :=
  observed_major hs fun e he => (h e he).imp_right fun hh => hh.2.2

theorem Coloured.sub (h : l.Coloured J B U m) (hd : D ⊆ B) (he : e ∉ D) :
    l.Coloured J D (U.erase e) m := by
  intro f hf
  exact (h f (hd hf)).imp_right fun hh =>
    ⟨mem_erase.mpr ⟨ne_of_mem_of_not_mem hf he,hh.1⟩,hh.2.1.sub hd,hh.2.2⟩

theorem Coloured.zero (h : l.Coloured J B U m) (e : Edge ℕ) (hj : l.Below j J) :
    l.Coloured J B (U.erase e) (writeOn m {e} (fun i => s.Z i (j i))) := by
  intro f hf
  by_cases hfe : f = e
  · subst f
    exact .inl ⟨j,hj,Eventually.of_forall fun _ => if_pos (mem_singleton_self _)⟩
  have hw (i : ℕ) : writeOn m {e} (fun i => s.Z i (j i)) i f = m i f :=
    if_neg (by simpa using hfe)
  rcases h f hf with ⟨k,hk,hf⟩|⟨hu,hl,k,hk,hf⟩
  · exact .inl ⟨k,hk,hf.mono fun i hi => (hw i).trans hi⟩
  exact .inr ⟨mem_erase.mpr ⟨hfe,hu⟩,hl,k,hk,hf.mono fun i hi => (hw i).trans hi⟩

theorem Coloured.push (h : l.Coloured J B U m) (hs : Sound B) (he : ({u,v} : Edge ℕ) ∉ B)
    (ha : a ∉ pts B) (hj : l.Below j J) :
    l.Coloured J (B ∪ page u v a) U (writeOn m (page u v a) (fun i => s.Z i (j i))) := by
  intro f hf
  by_cases hf' : f ∈ page u v a
  · exact .inl ⟨j,hj,Eventually.of_forall fun _ => if_pos hf'⟩
  have hb := (mem_union.mp hf).resolve_right hf'
  have hw (i : ℕ) : writeOn m (page u v a) (fun i => s.Z i (j i)) i f = m i f := if_neg hf'
  rcases h f hb with ⟨k,hk,hf⟩|⟨hu,hl,k,hk,hf⟩
  · exact .inl ⟨k,hk,hf.mono fun i hi => (hw i).trans hi⟩
  exact .inr ⟨hu,hl.push hb hs (ne_of_mem_of_not_mem hb he) ha,
    k,hk,hf.mono fun i hi => (hw i).trans hi⟩

end Cut
end Triadic.Fine
