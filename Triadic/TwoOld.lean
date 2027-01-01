import Triadic.Remaining

/-! # Two distinct previously used middle vertices incur two small factors -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

variable {A : SetOf} {B : Edges} {u v a b : ℕ}

theorem reverse_page (u v a : ℕ) : page u v a = page v u a := pair_comm _ _

theorem leg_disjoint (ha : a ∉ ({u,v} : Edge ℕ)) (hab : a ≠ b)
    {e f : Edge ℕ} (he : e ∈ page u v a) (hf : f ∈ page u v b) : f ≠ e := by
  intro h
  subst f
  have ha' : a ∈ e := by
    simp only [page,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> simp
  simp only [page,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl <;> simp_all

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {R : SetOf} {D U : Edges}
  {m n : Ink s} {e f : Edge ℕ}  {ρ : Pins s} {φ ψ : Factor s}

theorem choose_gate (s : Tower) (j : ℕ → ℕ) (p : Base A B u v) (a : ℕ) :
    ∃ e ∈ page u v a, e ∉ B ∧ ∃ f ∈ page u v a,
      ∀ i x, strip (s.edges j) u v a i x = gate s j e i x * gate s j f i x := by
  by_cases he : ({u,a} : Edge ℕ) ∈ B
  · exact ⟨{v,a},by simp [page],p.missing _ he,{u,a},by simp [page],
      fun i x => (s.strip_gate j u v a i x).trans (mul_comm _ _)⟩
  exact ⟨{u,a},by simp [page],he,{v,a},by simp [page],s.strip_gate _ _ _ _⟩

theorem double_collision (hs : l.Readable J) (p : Base A B u v) (hj : l.Below j J)
    (ha : a ∈ A \ {u,v}) (hb : b ∈ A \ {u,v}) (hab : a ≠ b)
    (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => strip (s.edges j) u v a i x * strip (s.edges j) u v b i x) := by
  obtain ⟨e,he,he',e',_,he''⟩ := choose_gate s j p a
  obtain ⟨f,hf,hf',f',_,hf''⟩ := choose_gate s j p b
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb,_⟩ := mem_sdiff.mp hb
  have hh := two_gates hs hj p.inside hm ((pts_edge he).trans (page_in p.cu p.cv ha))
    ((pts_edge hf).trans (page_in p.cu p.cv hb)) he' hf' (leg_disjoint ha' hab he hf)
    (((Controlled.one l A ρ).gate j e').gate j f')
  apply hh.congr
  exact Eventually.of_forall fun i x _ => by rw [he'',hf''];ring

theorem double_sum (hs : l.Readable J) (p : Base A B u v) (hj : l.Below j J)
    (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => ∑ a ∈ A \ {u,v}, ∑ b ∈ (A \ {u,v}).erase a,
        strip (s.edges j) u v a i x * strip (s.edges j) u v b i x) := by
  apply Pairing.sum (F := fun i x a => ∑ b ∈ (A \ {u,v}).erase a,
    strip (s.edges j) u v a i x * strip (s.edges j) u v b i x)
  intro a ha
  apply Pairing.sum (F := fun i x b => strip (s.edges j) u v a i x * strip (s.edges j) u v b i x)
  exact fun b hb => double_collision hs p hj ha (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm hm ρ

theorem strip_diff (h : l.Regular J) (p : Base A B u v) (hj : l.Below j J)
    (ha : a ∈ A \ {u,v}) (hm : l.Raw J B m) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => strip (s.edges j) u v a i x *
        (s.remaining A u v i (j i) x - s.x i (j i)^2)) := by
  obtain ⟨e,he,he',f,hf,he''⟩ := choose_gate s j p a
  apply (gate_diff h p hj ha hm he hf he' ρ).congr
  exact Eventually.of_forall fun i x _ => by rw [he'',mul_assoc]

end Cut
end Triadic.Fine
