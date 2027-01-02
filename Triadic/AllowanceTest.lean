import Triadic.History

/-! # Joint tests for the scalar fluctuation, all codegrees, and observations -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V T : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p H r : ℝ} {M : ℕ} {P : Probe V} {g : Cert V → Cert V → ℝ}

theorem FairTest.scale (h : FairTest A p g) {c : ℝ} (hc : 0 ≤ c) :
    FairTest A p (fun S I => c * g S I) := by
  intro S I i ho hi he
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left (h ho hi he) hc]

theorem FairTest.total {U : Finset T} {F : T → Cert V → Cert V → ℝ}
    (h : ∀ t ∈ U, FairTest A p (F t)) :
    FairTest A p (fun S I => ∑ t ∈ U, F t S I) := by
  intro S I i ho hi he
  dsimp only
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t ht => h t ht ho hi he

def distinctPairs (V : Type) [Fintype V] := (univ : Finset (V × V)).filter fun a => a.1 ≠ a.2

def commonFund (A : Palette) (p : ℝ) (S I : Cert V) :=
  ∑ a ∈ distinctPairs V, pairFund A p a.1 a.2 S I

theorem common_fair (V : Type) [Fintype V] (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    FairTest (V := V) A p (commonFund A p) :=
  by
  unfold commonFund
  refine FairTest.total (U := distinctPairs V) (F := fun a : V × V => pairFund A p a.1 a.2) ?_
  intro a ha
  have he : a.1 ≠ a.2 := (mem_filter.mp ha).2
  exact pair_fair A hp hp' he

theorem commonFund_initial (V : Type) [Fintype V] (A : Palette) (p : ℝ) :
    commonFund A p ∅ (coords V A) ≤ (Fintype.card V:ℝ)^2 := by
  simp only [commonFund,pair_initial,sum_const,nsmul_eq_mul,mul_one]
  have hh := card_le_univ (distinctPairs V)
  rw [Fintype.card_prod,← sq] at hh
  exact_mod_cast hh

theorem commonFund_nn (A : Palette) (p : ℝ) (S I : Cert V) : 0 ≤ commonFund A p S I :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem commonFund_le {x y : V} (hxy : x ≠ y) (A : Palette) (p : ℝ) (S I : Cert V) :
    pairFund A p x y S I ≤ commonFund A p S I :=
  single_le_sum (s := distinctPairs V) (a := (x,y)) (f := fun a : V × V => pairFund A p a.1 a.2 S I)
    (fun _ _ => (exp_pos _).le) (show (x,y) ∈ distinctPairs V from mem_filter.mpr ⟨mem_univ _,hxy⟩)

/-- An additional nonnegative test, in units of conditional probability. -/
structure Rider (V : Type) [Fintype V] where
  price : Palette → ℝ → Cert V → Cert V → ℝ
  nn : ∀ A p S I, 0 ≤ price A p S I
  fair : ∀ A p, 0 ≤ p → p < 1 → FairTest A p (price A p)

def Rider.empty (V : Type) [Fintype V] : Rider V :=
  ⟨fun _ _ _ _ => 0,fun _ _ _ _ => le_rfl,by
    intro A p hp hp' S I i h hi he
    simp⟩

structure Plan (V : Type) [Fintype V] where
  H : ℝ
  r : ℝ
  M : ℕ
  l : ℝ
  P : Probe V
  goal : Graph V → Prop
  positive : 0 < H
  small : l ≤ 1
  pos : 0 < l
  valid : ValidProbe l P
  extra : Rider V

namespace Plan
variable (b : Plan V)

def payoff (G : Graph V) := flag (b.goal G)

def fund (A : Palette) (p : ℝ) (S I : Cert V) (X : Tape V) :=
  quadraticFund A p b.M S I +
  b.H * ((exp b.r)⁻¹ * commonFund A p S I + b.P X)

def openRoom (A : Palette) (p : ℝ) (S I : Cert V) (X : Tape V) :=
  Observed A S I ∧ b.fund A p S I X + b.H * b.extra.price A p S I < b.H * score A S I p b.payoff

def cheap (A : Palette) (p : ℝ) :=
  2*b.M + b.H*((exp b.r)⁻¹*(Fintype.card V:ℝ)^2 + b.P 0) +
    b.H * b.extra.price A p ∅ (coords V A) <
    b.H * avg (coords V A) p (fun T => b.payoff (graph A T))

theorem start (h : b.cheap A p) : b.openRoom A p ∅ (coords V A) 0 := by
  refine ⟨.start,?_⟩
  rw [score_empty,fund,quadraticFund_start]
  exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (commonFund_initial V A p) (by positivity)) le_rfl)
    b.positive.le)) le_rfl) h

theorem fair (A : Palette) (hp : 0 ≤ p) (hp' : p < 1) (X : Tape V) (k : ℕ) :
    FairTest A p (fun S I => b.fund A p S I (freeze X k (innovation A p S I))) :=
  (quadratic_fair V A hp' b.M).add (((common_fair V A hp hp'.le).scale
    (show 0 ≤ (exp b.r)⁻¹ by positivity)).add
      (probe_fair b.valid.affine A hp' X k) |>.scale b.positive.le)

theorem advance {X : Tape V} {k : ℕ} (h : b.openRoom A p S I X) (hc : Current A p S I X k)
    (hp : 0 ≤ p) (hp' : p < 1) (hi : i ∈ I) (he : eligible A (graph A S) i) :
    b.openRoom A p S (I.erase i) (freeze X k (innovation A p S (I.erase i))) ∨
    b.openRoom A p (insert i S) (I.erase i)
      (freeze X k (innovation A p (insert i S) (I.erase i))) := by
  have ht : Room A p b.H b.payoff
      (fun S I => b.fund A p S I (freeze X k (innovation A p S I)) +
        b.H * b.extra.price A p S I) S I := by
    unfold Room
    dsimp only
    rw [hc.eq]
    exact h
  exact ht.next hp hp'.le ((b.fair A hp hp' X k).add
    ((b.extra.fair A p hp hp').scale b.positive.le)) hi he

end Plan
end Triadic
