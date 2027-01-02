import Triadic.Dated

/-! # Contribution of a single collision with a loose repeated edge -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

variable {z : ℝ}

theorem Precision.mass_empty (h : l.Precision ε) (A : SetOf) (ρ : Pins s) (m : Ink s) :
    l.Near ε (value A ∅ ∅ ρ m) 1 := by
  apply h.lift
  apply ((l.unit_volume (ρ := ρ) (empty_subset A) (Eventually.of_forall fun _ => by simp)).up
    (by decide : (-8:ℤ) ≤ -3)).of_eq
  exact Eventually.of_forall fun _ => by
    apply congrArg (fun a : ℝ => a - 1)
    exact mass_congr fun _ _ => by simp [word]

theorem Regular.reduce (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (he : e ∈ B) (hl : Loose B e) (hj : l.Timed J ε j)
    (heq : ∀ᶠ i in l.L, m i e = s.B i (j i))
    (hh : l.Near ε (value A ∅ (B.erase e) ρ m) z) :
    l.Near ε (value A ∅ B ρ m) (two.root*z) :=
  (hj.near.mul hh).replace (h.factor hb H hm he hl hj.le heq ρ) (by decide)

theorem Regular.contract (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (he : e ∈ B) (hl : Loose B e) (hj : l.Timed J ε j)
    (ht : l.Dated J ε (fun i => m i e))
    (hh : l.Near ε (value A ∅ (B.erase e) ρ m) z) :
    l.Near ε (avgPins A ∅ ρ (fun i x => words B m i x * gate s j e i x)) (two.root*z) := by
  obtain ⟨r,hr,h₁⟩ := hm.collapse_time h.read hb he hj ht
  have h₂ : l.Near ε (value A ∅ (B.erase e) ρ (writeOn m {e} (s.edges r))) z := by
    apply hh.of_eq
    filter_upwards with i
    rw [value,density,word_eq (B := B.erase e) (m := writeOn m {e} (s.edges r) i) (n := m i)
      (fun _ hf => if_neg (by simpa using (mem_erase.mp hf).1))]
    rfl
  have h₃ := h.reduce hb H (hm.update hr.le _) he hl hr
    (Eventually.of_forall fun _ => if_pos (mem_singleton_self _)) h₂
  apply h₃.replace (d := -4) _ (by decide)
  apply (h₁ (Controlled.one l A ρ)).of_eq
  exact Eventually.of_forall fun _ => by simp only [avgPins,words,value,density,mul_one,mass_sub]

theorem Regular.collision (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 3)
    (hm : l.Raw J B m) (he : ({u,a} : Edge ℕ) ∈ B) (hf : ({v,a} : Edge ℕ) ∉ B)
    (hv : v ∈ A) (ha : v ≠ a) (hl : Loose (insert {v,a} B) {u,a}) (hj : l.Timed J ε j)
    (ht : l.Dated J ε (fun i => m i {u,a}))
    (hh : l.Near ε (value A ∅ ((insert {v,a} B).erase {u,a}) ρ
      (writeOn m {{v,a}} (s.edges j))) z) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words B m i x * strip (s.edges j) u v a i x)) (two.root*z) := by
  have hd := on_insert_edge hb (pair_in hv (hb (right_pt he)))
  have hneq := ne_of_mem_of_not_mem he hf
  have h₁ : l.Dated J ε (fun i => writeOn m {{v,a}} (s.edges j) i {u,a}) := by
    simpa only [writeOn,if_neg (show ({u,a} : Edge ℕ) ∉ ({{v,a}} : Edges) by
      simpa using hneq)] using ht
  apply (h.contract hd (H.chord ha) (hm.add hj.le _) (mem_insert_of_mem he) hl hj h₁ hh).of_eq
  filter_upwards with i
  rw [← mass_smul]
  refine mass_congr fun x _ => ?_
  dsimp only [words]
  rw [s.strip_gate,write_one hf,gate,edge_duo,gate,edge_duo,Tower.edges,Tower.B]
  ring

end Cut
end Triadic.Fine
