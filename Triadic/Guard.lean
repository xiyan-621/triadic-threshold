import Triadic.History

/-!
# Sufficient tests on a common tape
A property is enforced by a nonnegative probe on the box. Failure of the
property costs at least one. The inputs to a property can include every round.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V T : Type} {l a b : ℝ} {R S : Tape V → Prop}

def Certified (l a : ℝ) (R : Tape V → Prop) :=
  ∃ P : Probe V, ValidProbe l P ∧ P 0 ≤ a ∧
    ∀ X, InBox l X → P X < 1 → R X

namespace Certified

theorem mono (h : Certified l a R) (hab : a ≤ b) (hs : ∀ X, InBox l X → R X → S X) :
    Certified l b S := by
  obtain ⟨P,hp,ha,hr⟩ := h
  exact ⟨P,hp,ha.trans hab,fun X hx hx' => hs X hx (hr X hx hx')⟩

theorem trivial (h : 0 ≤ a) (hr : ∀ X, InBox l X → R X) : Certified l a R :=
  ⟨_,ValidProbe.empty l,h,fun X hx _ => hr X hx⟩

theorem and (h : Certified l a R) (h' : Certified l b S) :
    Certified l (a+b) (fun X => R X ∧ S X) := by
  obtain ⟨P,hp,ha,hr⟩ := h
  obtain ⟨Q,hq,hb,hs⟩ := h'
  exact ⟨_,hp.add hq,add_le_add ha hb,fun X hx hx' =>
    ⟨hr X hx ((le_add_of_nonneg_right (hq.pos _ hx)).trans_lt hx'),
     hs X hx ((le_add_of_nonneg_left (hp.pos _ hx)).trans_lt hx')⟩⟩

theorem all (U : Finset T) (R : T → Tape V → Prop)
    (h : ∀ i ∈ U, Certified l a (R i)) :
    Certified l (U.card*a) (fun X => ∀ i ∈ U, R i X) := by
  induction U using Finset.induction_on with
  | empty => exact trivial (by simp) (by simp)
  | @insert i U hi ih =>
    have hs := (h i (mem_insert_self _ _)).and (ih fun j hj => h j (mem_insert_of_mem hj))
    exact hs.mono (by rw [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one];exact le_of_eq (by ring))
      (fun _ _ hh j hj => (mem_insert.mp hj).elim (fun he => he.symm ▸ hh.1) (hh.2 j))

end Certified

namespace Corners
variable {J E U D Ω : Type} [Fintype E] [Fintype J] [Nonempty J] [Fintype Ω]
  {B : Finset D} {g : Ω → D → E}

theorem poly_test (hl : 0 < l) (X : E → J → ℝ) (j : D → J)
    (hs : ∀ x, Set.InjOn (g x) B) :
    test l 1 (poly B g j) X = poly B g j X := by
  unfold poly
  rw [test_sum (f := fun a x => ∏ i ∈ B, x (g a i) (j i))]
  exact sum_congr rfl fun a _ => test_monomial hl one_pos X B (g a) j (hs a)

variable [Fintype V] {A : Finset U} {D₀ : Finset D} {w : D → U}
  {f : Ω → U → V} {G : Ω → D → Edge V}

def table (τ : J → ℕ) (X : Tape V) : Edge V → J → ℝ := fun e j => X e (τ j)

def monitor (l : ℝ) (B : Finset D) (G : Ω → D → Edge V) (j : D → J)
    (τ : J → ℕ) (m : ℕ) (X : Tape V) :=
  test l 1 (fun Y => (poly B G j Y)^m) (table τ X)

theorem monitor_valid (hl : 0 < l) (B : Finset D) (G : Ω → D → Edge V) (j : D → J)
    (τ : J → ℕ) {m : ℕ} (hm : Even m) : ValidProbe l (monitor l B G j τ m) := by
  constructor
  · intro X Y Z i p hs he
    refine test_step _ _ _ i (fun e hn => ?_) (fun j => he (τ j))
    exact ⟨by funext a;exact congrFun (hs e hn).1 _,by funext a;exact congrFun (hs e hn).2 _⟩
  intro X hx
  refine sum_nonneg fun a _ => mul_nonneg (prob_nonneg hl one_pos ?_ _) (hm.pow_nonneg _)
  exact fun e j => hx e (τ j)

theorem test_trigger {k : ℕ} (hl : 0 < l) (j : D → J) (τ : J → ℕ)
    (hs : ∀ x, Set.InjOn (G x) B) {X : Tape V} (hx : InBox l X) :
    |poly B G j (table τ X)|^(2^(k+1)) ≤ monitor l B G j τ (2^(k+1)) X := by
  have hpow : Even (2^(k+1)) := even_two.pow_of_ne_zero (by omega)
  rw [hpow.pow_abs,← poly_test hl _ j hs]
  exact test_power hl one_pos (fun e a => hx e (τ a)) _ _

end Corners
end Triadic
