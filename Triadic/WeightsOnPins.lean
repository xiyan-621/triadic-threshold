import Triadic.RootCone

/-!
# Weights supported on a set of names

A single coefficient bounds the ratio to an absolute product on the
marked edges. Its allowed order is independent of the vertex assignment.
-/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names
abbrev Factor (s : Tower) := ∀ i, Map (s.V i) → ℝ

def avgPins {s : Tower} (A R : SetOf) (ρ : Pins s) (φ : Factor s) (i : ℕ) :=
  Names.mass A R (ρ i) (φ i)
def mix {s : Tower} (φ : Factor s) (B : Edges) (m : Ink s) : Factor s :=
  fun i x => φ i x * word B (m i) x
def integral {s : Tower} (A R : SetOf) (B : Edges) (ρ : Pins s)
    (φ : Factor s) (m : Ink s) := avgPins A R ρ (mix φ B m)

namespace Cut
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R S U : SetOf} {B P Q : Edges}
  {d e : ℤ} {φ ψ : Factor s} {m : Ink s}

structure Weight (l : Cut s) (J : ℕ → ℕ) (S : SetOf) (P : Edges)
    (d : ℤ) (φ : Factor s) : Prop where
  dep : ∀ i, Local S (φ i)
  size : ∃ c, l.O d c ∧ ∀ᶠ i in l.L, 0 ≤ c i ∧ ∀ x ∈ inj (s.V i) S,
    |φ i x| ≤ c i * word P (s.vault J i) x

theorem Weight.one : l.Weight J S ∅ 0 (fun _ _ => 1) :=
  ⟨fun _ => Local.const _,fun_const⟩ where
    fun_const : ∃ c, l.O 0 c ∧ ∀ᶠ i in l.L, 0 ≤ c i ∧ ∀ x ∈ inj (s.V i) S,
        |(1:ℝ)| ≤ c i * word ∅ (s.vault J i) x :=
      ⟨_,Rate.const 1,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ _ => by simp [word]⟩⟩

theorem Weight.scalar (hf : ∀ i, Local S (φ i))
    (h : ∀ x : Pins s, (∀ᶠ i in l.L, x i ∈ inj (s.V i) S) → l.O d (fun i => φ i (x i))) :
    l.Weight J S ∅ d φ := by
  obtain ⟨g,hg,hg'⟩ := uniform (fun i => inj (s.V i) S) φ h
  exact ⟨hf,_,hg,hg'.mono fun _ hi => ⟨hi.1,fun x hx => by simpa [word] using hi.2 x hx⟩⟩

theorem Weight.widen (h : l.Weight J S P d φ) (hp : pts P ⊆ S) (hs : S ⊆ U) :
    l.Weight J U P d φ := by
  obtain ⟨c,hc,hc'⟩ := h.size
  refine ⟨fun i => (h.dep i).mono hs,c,hc,?_⟩
  filter_upwards [hc'] with i hi
  refine ⟨hi.1,fun x hx => ?_⟩
  have he (a) (ha : a ∈ S) : restrict S x a = x a := restrict_in ha
  have hh := hi.2 _ (inj_restrict hx hs)
  rwa [h.dep i _ _ he,word_local hp _ _ _ he] at hh

theorem Weight.mul (h : l.Weight J S P d φ) (k : l.Weight J S Q e ψ) (hd : Disjoint P Q) :
    l.Weight J S (P ∪ Q) (d+e) (fun i x => φ i x * ψ i x) := by
  obtain ⟨c,hc,hc'⟩ := h.size
  obtain ⟨b,hb,hb'⟩ := k.size
  refine ⟨fun i => (h.dep i).mul (k.dep i),_,hc.mul hb,?_⟩
  filter_upwards [hc',hb'] with i hi hj
  refine ⟨mul_nonneg hi.1 hj.1,fun x hx => ?_⟩
  rw [abs_mul,word_union hd,mul_mul_mul_comm (c i)]
  exact mul_le_mul (hi.2 x hx) (hj.2 x hx) (abs_nonneg _)
    ((abs_nonneg _).trans (hi.2 x hx))

theorem Weight.times (h : l.Weight J S P d φ) (k : l.Weight J S ∅ e ψ) :
    l.Weight J S P (d+e) (fun i x => φ i x * ψ i x) := by
  simpa only [union_empty] using h.mul k (disjoint_empty_right _)

theorem Weight.of_eq (h : l.Weight J S P d φ) (he : ∀ i x, ψ i x = φ i x) :
    l.Weight J S P d ψ := by
  rwa [show ψ = φ from funext fun i => funext (he i)]

theorem Weight.word (hb : pts B ⊆ S)
    (h : ∀ᶠ i in l.L, ∀ e ∈ B, ∀ a, |m i e a| ≤ s.env i (J i) a) :
    l.Weight J S B 0 (fun i => Names.word B (m i)) := by
  refine ⟨fun _ => word_local hb _,_,Rate.const 1,?_⟩
  exact h.mono fun i hi => ⟨zero_le_one,fun _ _ => by
    rw [one_mul];exact word_abs_le (n := s.vault J i) fun e he => hi e he _⟩

theorem Weight.absolute (h : l.Weight J S P d φ) (hs : l.Readable J)
    (hr : R ⊆ A) (ha : S ⊆ A) (hp : pts P ⊆ S) (ht : Tame R P) (ρ : Pins s) :
    l.O d (avgPins A R ρ (fun i x => |φ i x|)) := by
  obtain ⟨c,hc,hc'⟩ := (h.widen hp ha).size
  apply (hc.mulR (majorant hs (hp.trans ha) hr ht ρ)).of_le
  filter_upwards [hc'] with i hi
  refine le_trans ?_ (le_abs_self _)
  unfold avgPins value density
  rw [← mass_smul]
  refine mass_dom fun x hx => ?_
  rw [abs_abs]
  exact hi.2 x (pinned_iff.mp hx).1

end Cut
end Triadic.Fine
