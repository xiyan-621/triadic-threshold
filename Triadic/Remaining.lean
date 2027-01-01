import Triadic.LooseFactor

/-! # Integrating over one extra page -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem Regular.remaining (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (hu : u ∈ A) (hv : v ∈ A) (hd : u ≠ v)
    (he : ({u,v} : Edge ℕ) ∉ B) (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m)
      (fun i x => s.remaining A u v i (j i) x - s.x i (j i)^2) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  apply Rate.of_eq (h.page_factor hb H hm hu hv hd he hj ha ρ)
  filter_upwards with i
  rw [avgPins,value,density,value,density,← mass_smul]
  have hh := fill_path (ρ := ρ i) (empty_subset _) ha hu hv (word_local hb (m i)) (s.B i (j i))
  simp only [words,mul_sub,mass_sub,Tower.remaining]
  rw [hh]
  congr 1
  · apply mass_congr
    intro x _
    rw [write_page hd (touch hu ha) (fun h' => ha (hb h'))]
    rfl
  exact mass_congr fun _ _ => mul_comm _ _

theorem Controlled.one (l : Cut s) (A : SetOf) (ρ : Pins s) :
    l.Controlled A ρ (fun _ _ => 1) := fun _ _ => Rate.const 1

theorem Controlled.diff (hs : l.Readable J) (hj : l.Below j J)
    (hu : u ∈ A) (hv : v ∈ A) (hd : u ≠ v) (ρ : Pins s) :
    l.Controlled A ρ (fun i x => s.remaining A u v i (j i) x - s.x i (j i)^2) :=
  fun x hx => (hs.remaining_rate (ξ := x) hj (pin_ne hx hu hv hd) A).sub
    ((hs.x_bound hj).soft.pow 2)

theorem two_gates (hs : l.Readable J) (hj : l.Below j J)
    (hb : pts B ⊆ A) (hm : l.Raw J B m) (hea : e ⊆ A) (hfa : f ⊆ A)
    (he : e ∉ B) (hf : f ∉ B) (hfe : f ≠ e) (hφ : l.Controlled A ρ φ) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => gate s j e i x * (gate s j f i x * φ i x)) :=
  Pairing.new_gate (d := -4) he ((hm.add hj e).new_gate hs (on_insert_edge hb hea)
    (fun h => hf ((mem_insert.mp h).resolve_left hfe)) hfa hj hφ)

theorem gate_diff (h : l.Regular J) (p : Base A B u v) (hj : l.Below j J)
    (ha : a ∈ A \ {u,v}) (hm : l.Raw J B m)
    (he : e ∈ page u v a) (hf : f ∈ page u v a)
    (hnew : e ∉ B) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => gate s j e i x * (gate s j f i x *
        (s.remaining A u v i (j i) x - s.x i (j i)^2))) := by
  obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
  have hp := page_in p.cu p.cv ha
  have h₁ := on_insert_edge p.inside ((pts_edge he).trans hp)
  have h₂ : Class ∅ (insert e B) 2 := by
    simp only [page,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact p.small.chord (touch (mem_insert_self _ _) hna)
    exact p.small.chord (touch (by simp) hna)
  have h₃ : ({u,v} : Edge ℕ) ∉ insert e B := by
    intro h'
    have he' := (mem_insert.mp h').resolve_right p.absent
    rw [← he'] at he
    exact touch (by simp : v ∈ ({u,v} : Edge ℕ)) hna
      (mem_page he (touch (mem_insert_self _ _) hna)).1
  apply Pairing.new_gate (d := -4) hnew
  have hm' := hm.add hj e
  apply hm'.either_gate h.read h₁ ((pts_edge hf).trans hp) hj
    (Controlled.diff h.read hj p.cu p.cv p.diff ρ)
  intro _ k hk
  exact h.remaining h₁ h₂ (hm'.update hk f) p.cu p.cv p.diff h₃ hj ρ

end Cut
end Triadic.Fine
