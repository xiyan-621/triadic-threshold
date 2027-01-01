import Triadic.Incidence
import Triadic.CommonTail

/-!
# Frozen observations

Column t holds the innovation at the end of round t. As yet unfilled
columns all carry the current value. Revealing one book therefore updates
one entire row, even for a statistic with many different observation times.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
abbrev Tape (V : Type) := Edge V → ℕ → ℝ
abbrev Probe (V : Type) := Tape V → ℝ
variable {V T : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {X : Tape V} {p l : ℝ} {k : ℕ} {P Q : Probe V}

def InBox (l : ℝ) (X : Tape V) := ∀ e t, X e t ∈ Set.Icc (-l) 1

def AffineProbe (P : Probe V) :=
  ∀ (X Y Z : Tape V) (i : Edge V) (p : ℝ),
    (∀ e, e ≠ i → Y e = X e ∧ Z e = X e) →
    (∀ t, (1-p)*Y i t+p*Z i t=X i t) → (1-p)*P Y + p*P Z = P X

structure ValidProbe (l : ℝ) (P : Probe V) : Prop where
  affine : AffineProbe P
  pos : ∀ X, InBox l X → 0 ≤ P X

namespace ValidProbe

omit [Fintype V] in
theorem empty (l : ℝ) : ValidProbe (V := V) l (fun _ => 0) :=
  ⟨fun _ _ _ _ _ _ _ => by ring,fun _ _ => le_rfl⟩

omit [Fintype V] in
theorem add (h : ValidProbe l P) (hq : ValidProbe l Q) :
    ValidProbe l (fun X => P X + Q X) := by
  refine ⟨?_,fun X hx => add_nonneg (h.pos X hx) (hq.pos X hx)⟩
  intro X Y Z i p hs he
  dsimp only
  linarith only [h.affine X Y Z i p hs he,hq.affine X Y Z i p hs he]

omit [Fintype V] in
theorem scale (h : ValidProbe l P) {c : ℝ} (hc : 0 ≤ c) :
    ValidProbe l (fun X => c * P X) := by
  refine ⟨?_,fun X hx => mul_nonneg hc (h.pos X hx)⟩
  intro X Y Z i p hs he
  dsimp only
  rw [← h.affine X Y Z i p hs he]
  ring

omit [Fintype V] in
theorem total {U : Finset T} {F : T → Probe V} (h : ∀ t ∈ U, ValidProbe l (F t)) :
    ValidProbe l (fun X => ∑ i ∈ U, F i X) := by
  refine ⟨?_,fun X hx => sum_nonneg (fun i hi => (h i hi).pos X hx)⟩
  intro X Y Z i p hs he
  dsimp only
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun a ha => (h a ha).affine X Y Z i p hs he

end ValidProbe

def freeze (X : Tape V) (k : ℕ) (v : Edge V → ℝ) : Tape V :=
  fun e t => if t < k then X e t else v e

def Current (A : Palette) (p : ℝ) (S I : Cert V) (X : Tape V) (k : ℕ) :=
  ∀ e, ∀ t ≥ k, X e t = innovation A p S I e

theorem Current.next (h : Current A p S I X k) : Current A p S I X (k+1) :=
  fun e t ht => h e t (by omega)

theorem Current.eq (h : Current A p S I X k) :
    freeze X k (innovation A p S I) = X := by
  funext e t
  unfold freeze
  split
  · rfl
  exact (h e t (by omega)).symm

theorem current_freeze (A : Palette) (p : ℝ) (S I : Cert V) (X : Tape V) (k : ℕ) :
    Current A p S I (freeze X k (innovation A p S I)) k :=
  fun _ _ ht => if_neg (not_lt.mpr ht)

theorem probe_fair (h : AffineProbe P) (A : Palette) (hp' : p < 1)
    (X : Tape V) (k : ℕ) :
    FairTest A p (fun S I => P (freeze X k (innovation A p S I))) := by
  intro S I i ho hi he
  refine le_of_eq (h _ _ _ i.1 p ?_ ?_)
  · intro e hn
    have ht := innovation_fixed ho hi he p (Ne.symm hn)
    exact ⟨by funext t; simp only [freeze,ht.1],by funext t; simp only [freeze,ht.2]⟩
  · intro t
    simp only [freeze]
    split
    · ring
    exact innovation_step ho hi he hp'

omit [Fintype V] in
theorem freeze_twice (X : Tape V) (k : ℕ) (v u : Edge V → ℝ) :
    freeze (freeze X k v) k u = freeze X k u := by
  funext e t
  by_cases h : t < k <;> simp [freeze,h]

end Triadic
