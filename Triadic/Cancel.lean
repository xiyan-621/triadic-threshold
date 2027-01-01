import Triadic.OneEdge

/-!
# Cancellation when one centred edge is outside the triangles

The outer induction is on a cover of the non-loose edges. In the inner
induction an edge can be deleted or changed to an admissible mark without
enlarging that cover. A replacement inside a triangle deletes its spine
before adding any pages.
-/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

def Admissible (l : Cut s) (J : ℕ → ℕ) (B : Edges) (m : Ink s) (e : Edge ℕ) :=
  l.ObservedZ J m e ∨ Loose B e ∧ l.ObservedX J m e

def Pending (l : Cut s) (J : ℕ → ℕ) (B D : Edges) (m : Ink s) :=
  l.Raw J B m ∧ ∀ e ∈ B, e ∈ D ∨ l.Admissible J B m e

theorem Admissible.move (h : l.Admissible J B m e) (hd : D ⊆ B) (he : ∀ i, n i e = m i e) :
    l.Admissible J D n e := by
  rcases h with ⟨k,hk,hk'⟩|⟨hl,k,hk,hk'⟩
  · exact .inl ⟨k,hk,hk'.mono fun i hi => (he i).trans hi⟩
  exact .inr ⟨hl.sub hd,k,hk,hk'.mono fun i hi => (he i).trans hi⟩

theorem Pending.drop (h : l.Pending J B D m) (e : Edge ℕ) :
    l.Pending J (B.erase e) (D.erase e) m := by
  refine ⟨h.1.sub (erase_subset _ _),fun f hf => ?_⟩
  exact (h.2 f (mem_erase.mp hf).2).imp (fun hh => mem_erase.mpr ⟨(mem_erase.mp hf).1,hh⟩)
    fun hh => hh.move (erase_subset _ _) (fun _ => rfl)

theorem Pending.paint (h : l.Pending J B D m) {K : Kernel s}
    (hk : l.Admissible J B (writeOn m {e} K) e) :
    l.Pending J B (D.erase e) (writeOn m {e} K) := by
  have hw (f) (hf : f ≠ e) (i) : writeOn m {e} K i f = m i f :=
    if_neg (by simpa using hf)
  constructor
  · intro f hf
    by_cases he : f = e
    · subst f; exact .inl (hk.imp_right And.right)
    rcases h.1 f hf with h'|⟨k,hk,hh⟩
    · exact .inl (h'.congr (hw f he))
    exact .inr ⟨k,hk,hh.mono fun i hi => (hw _ he i).trans hi⟩
  intro f hf
  by_cases he : f = e
  · subst f;exact .inr hk
  exact (h.2 f hf).imp (fun hh => mem_erase.mpr ⟨he,hh⟩)
    (fun hh => hh.move Subset.rfl (hw _ he))

theorem cancel_step (h : ∀ D ⊂ U, l.Cancel J D) (hs : l.Readable J)
    (hc : l.Counts J ∅ 2 true (-4)) (D : Edges) :
    ∀ {A B m f}, pts B ⊆ A → Class ∅ B 2 → Covered U B → l.Pending J B D m →
      f ∈ B → Loose B f → l.Centre J m f → ∀ ρ, l.O (-4) (value A ∅ B ρ m) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro A B m f hb H hu hm hf hl hc' ρ
    by_cases ha : ∀ e ∈ B, l.Admissible J B m e
    · exact hc (empty_subset _) hb ⟨H,by simp⟩ ⟨f,hf⟩
        (fun e he => (ha e he).imp_right fun hh => ⟨he,hh⟩) ρ
    push_neg at ha
    obtain ⟨e,he,ha⟩ := ha
    have hn : f ≠ e := by
      intro heq;subst e
      exact ha (hc'.imp_right fun hh => ⟨hl,hh⟩)
    have hm' := erase_ssubset ((hm.2 _ he).resolve_right ha)
    by_cases he' : Loose B e
    · have h₀ := ih _ hm' ((pts_mono (erase_subset e B)).trans hb) (H.sub (erase_subset _ _))
        (hu.sub (erase_subset _ _)) (hm.drop e) (mem_erase.mpr ⟨hn,hf⟩)
        (hl.sub (erase_subset _ _)) hc' ρ
      obtain ⟨k,hk,hk'⟩ := (hm.1 e he).resolve_left
        (fun hh => ha (hh.imp_right fun h' => ⟨he',h'⟩))
      have hw := hm.paint (e := e) (K := s.centered k)
        (.inr ⟨he',k,hk,Eventually.of_forall fun _ => if_pos (mem_singleton_self _)⟩)
      have h₁ := ih _ hm' hb H hu hw hf hl (hc'.away (by simpa using hn) _) ρ
      apply Pairing.finish_edge he
      have h₂ : l.Pairing true (-4) A ∅ ρ (words (B.erase e) m) (fun i _ => s.x i (k i)) :=
        Pairing.constant (η := words (B.erase e) m) (A := A) (R := ∅) (ρ := ρ)
          h₀ (hs.x_bound hk).soft
      apply ((Pairing.at_edge he h₁).add h₂).congr
      filter_upwards [hk'] with i hi
      intro x _
      rw [hi,Tower.centered,Tower.X,sub_add_cancel]
    have heU := (hu e he).resolve_right he'
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (H.sound _ he)
    apply Cancel.dense_edge (h _ (erase_ssubset heU)) hs hb H hu hm.1 hf hl hc' he hn
      (fun hz => ha (.inl hz)) ρ
    intro k hk
    exact ih _ hm' hb H hu (hm.paint (.inl ⟨k,hk,Eventually.of_forall fun _ =>
      if_pos (mem_singleton_self _)⟩)) hf hl (hc'.away (by simpa using hn) _) ρ

theorem Regular.cancel (h : l.Regular J) (U : Edges) : l.Cancel J U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro A B m f hb H hu hm hf hl hc ρ
    exact cancel_step ih h.read h.facts.2.1 B hb H hu ⟨hm,fun _ he => .inl he⟩ hf hl hc ρ

theorem Regular.loose (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (hf : f ∈ B) (hl : Loose B f) (hc : l.Centre J m f) (ρ : Pins s) :
    l.O (-4) (value A ∅ B ρ m) :=
  h.cancel B hb H (fun _ he => .inl he) hm hf hl hc ρ

theorem Regular.test (h : l.Regular J) (u v : ℕ) (f : Edge ℕ) :
    l.Tests J (fun _ => True) u v f (fun _ _ => 1) := by
  intro A B m H _ hm hf ρ
  apply (h.loose H.dom H.ok hm H.mem H.flat_at hf ρ).of_eq
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => mul_one _

end Cut
end Triadic.Fine
