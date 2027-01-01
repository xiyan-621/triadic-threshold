import Triadic.OfferProfile

/-!
# Simultaneous choice of a trajectory

Whenever the initial cost is smaller than the probability of the requested
outcome times H, one can choose a path and retain strict room throughout.
No union bound over arbitrary histories is used.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {b : Plan V} {p : ℝ}

structure Record (b : Plan V) (A : Palette) (p : ℝ) (k : ℕ) where
  S : Cert V
  I : Cert V
  X : Tape V
  room : b.openRoom A p S I X
  current : Current A p S I X k

namespace Record
variable {k : ℕ} (d : Record b A p k)

def G := graph A d.S

theorem sound : Sound d.G := graph_sound _ _
theorem current_eq (e : Edge V) : d.X e k = innovation A p d.S d.I e :=
  d.current e k le_rfl

def Follows (f : Record b A p (k+1)) :=
  d.G ⊆ f.G ∧ Limited A d.G f.I ∧ Processed A d.G f.S f.I ∧
    (∀ e, ∀ t ≤ k, f.X e t = d.X e t)

theorem extend (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ f : Record b A p (k+1), d.Follows f := by
  obtain ⟨T,J,Y,hg,hr,hc,hl,hs,hy⟩ := next_sweep hp hp' d.room d.current
  exact ⟨⟨T,J,Y,hr,hc⟩,hg,hl,hs,hy⟩

def first (h : b.cheap A p) : Record b A p 0 :=
  ⟨∅,coords V A,0,b.start h,(Plan.initial_state h).2⟩

def line (hp : 0 ≤ p) (hp' : p < 1) (h : b.cheap A p) : ∀ k, Record b A p k
  | 0 => first h
  | k+1 => ((line hp hp' h k).extend hp hp').choose

end Record

structure RoundPath (b : Plan V) (A : Palette) (p : ℝ) where
  hp : 0 ≤ p
  hp' : p < 1
  d : ∀ k, Record b A p k
  start : (d 0).G = ∅
  empty : (d 0).X = 0
  step : ∀ k, (d k).Follows (d (k+1))

def Plan.path (hp : 0 ≤ p) (hp' : p < 1) (h : b.cheap A p) : RoundPath b A p where
  hp := hp
  hp' := hp'
  d := Record.line hp hp' h
  start := graph_start A
  empty := rfl
  step k := ((Record.line hp hp' h k).extend hp hp').choose_spec

namespace RoundPath
variable (a : RoundPath b A p) {k j : ℕ}

def G (k : ℕ) := (a.d k).G
def Z (k : ℕ) := innovation A p (a.d k).S (a.d k).I
def total (k : ℕ) := ∑ e ∈ allPairs V, a.Z k e
def inside (k : ℕ) := InBox b.l (a.d k).X

theorem sound (k : ℕ) : Sound (a.G k) := (a.d k).sound

theorem increasing : Monotone a.G :=
  monotone_nat_of_le_succ (fun k => (a.step k).1)

theorem tape_eq (hj : j ≤ k) (e : Edge V) : (a.d k).X e j = a.Z j e := by
  induction k,hj using Nat.le_induction with
  | base => exact (a.d j).current_eq e
  | succ k h ih => exact ((a.step k).2.2.2 e j h).trans ih

theorem inside_zero : a.inside 0 := by
  rw [inside,a.empty]
  exact fun _ _ => ⟨neg_nonpos.mpr b.pos.le,zero_le_one⟩

theorem inside_step (h : a.inside k) (ho : ∀ e, odds p (offered A (a.G k) e).card ≤ b.l) :
    a.inside (k+1) :=
  next_box a.hp a.hp' (a.d (k+1)).current (a.step k).2.1 (a.step k).2.2.2 h ho

theorem controlled (h : a.inside k) :
    ControlledRound b A p (a.d k).S (a.d k).I (a.d k).X :=
  ⟨(a.d k).room,h,current_cheap (a.d k).current h⟩

theorem coarse (h : a.inside k) : (a.total k)^2 < b.H+2*(a.G k).card :=
  (a.controlled h).coarse a.hp a.hp'

theorem scalar (h : a.inside k) (hm : (a.G k).card ≤ b.M) : |a.total k| < √b.H :=
  (a.controlled h).scalar a.hp a.hp' hm

theorem probe (h : a.inside k) (hm : (a.G k).card ≤ b.M) : b.P (a.d k).X < 1 :=
  ((a.controlled h).tests a.hp a.hp' hm).1

theorem stalled (h : a.inside (k+1)) (hm : (a.G (k+1)).card ≤ b.M)
    (he : a.G (k+1) = a.G k) : b.goal (a.G (k+1)) := by
  have hx : Processed A (a.G k) (a.d (k+1)).S (a.d (k+1)).I := (a.step k).2.2.1
  rw [← he] at hx
  exact (a.controlled h).success a.hp a.hp' hm hx

theorem consistent (h : a.inside k) (hm : (a.G k).card ≤ b.M) :
    ∃ G : Graph V, a.G k ⊆ G ∧ b.goal G := by
  by_contra! ht
  have hh (T : Cert V) : b.payoff (graph A ((a.d k).S ∪ T)) = 0 :=
    flag_false (ht _ (graph_mono A subset_union_left))
  have hp := (a.controlled h).possible a.hp a.hp' hm
  simp only [score,hh,avg_const] at hp
  exact lt_irrefl _ hp

end RoundPath
end Triadic
