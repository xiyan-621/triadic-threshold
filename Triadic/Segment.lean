import Triadic.ShortSegment

/-! # Constructing a self-improving initial segment -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower) {i j : ℕ}

def regular (i j : ℕ) := s.safe i j ∧ ∀ k, k+1 ≤ j →
  |s.bias i k| ≤ s.v i^(-1:ℤ) ∧ ∀ x y, x ≠ y → s.goodPair i k x y

def valid (i j : ℕ) := s.regular i j ∧ s.smallPairs i j

theorem valid_zero (i : ℕ) : s.valid i 0 := by
  refine ⟨⟨s.safe_zero i,by intro k hk;omega⟩,?_⟩
  intro x y _
  simpa [common,s.zero,co,adj] using sq_nonneg (log (s.t i))

theorem regular_extend (h : s.regular i j) (hs : s.safe i (j+1))
    (hb : |s.bias i j| ≤ s.v i^(-1:ℤ)) (hp : ∀ x y, x ≠ y → s.goodPair i j x y) :
    s.regular i (j+1) := by
  refine ⟨hs,fun k hk => ?_⟩
  by_cases he : k = j
  · subst k; exact ⟨hb,hp⟩
  exact h.2 k (by omega)

theorem good_env (h : s.regular i j) {k : ℕ} (hk : k+1 ≤ j) (x y : s.V i) (hxy : x ≠ y) :
    |s.remainder i (k+1) k (s.lin i k) (s.c i/2) x y| ≤
      s.v i ^ (-1:ℤ) * s.env i j (duo x y) := by
  have hp := s.v_pos i
  refine ((h.2 k hk).2 x y hxy).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [s.env_big h.1.2.1 hk (duo x y),s.cap_pos i,s.reserve_pos]

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ}

def Regular (l : Cut s) (J : ℕ → ℕ) := ∀ᶠ i in l.L, s.regular i (J i)
def Valid (l : Cut s) (J : ℕ → ℕ) := ∀ᶠ i in l.L, s.valid i (J i)

theorem Regular.read (h : l.Regular J) : l.Readable J := h.mono fun _ hi => hi.1
theorem Valid.reg (h : l.Valid J) : l.Regular J := h.mono fun _ hi => hi.1

theorem Regular.bias (h : l.Regular J) : l.SmallBias J (-1) := by
  intro k hk
  apply (Rate.zpow_v (-1)).of_le
  exact (h.and hk).mono fun i hi => (hi.1.2 _ hi.2).1.trans (le_abs_self _)

theorem Regular.short (h : l.Regular J) : l.ShortTail J := h.bias.short h.read (by decide)

theorem Regular.approx (h : l.Regular J) : l.Approx J := by
  intro k hk
  rcases l.cases (fun i => k i = 0) with he|he
  · refine ⟨k,fun _ => 0,fun _ => 0,hk,Rate.zero,Rate.zero,fun _ => 0,Rate.zero,?_⟩
    filter_upwards [he] with i hi
    simp [Tower.remainder,hi,s.X_zero,s.Z_zero]
  let a := fun i => k i-1
  have he' : ∀ᶠ i in l.L, a i+1 = k i := he.mono fun _ hi =>
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
  have ha : l.Below (fun i => a i+1) J := (he'.and hk).mono fun _ hi => hi.1.le.trans hi.2
  refine ⟨a,fun i => s.lin i (a i),fun i => s.c i/2,ha.prev,
    (h.read.lin_rate ha.prev).soft,(l.rateC.div 2).soft,
    fun i => s.v i ^ (-1:ℤ),Rate.zpow_v _,?_⟩
  filter_upwards [h,ha,he'] with i hi ha he
  have hp := s.v_pos i
  rw [← he]
  exact ⟨by positivity,s.good_env hi ha⟩

theorem Regular.facts (h : l.Regular J) :
    l.SmallBias J (-2) ∧ l.Counts J ∅ 2 true (-4) ∧ l.SmallBias J (-4) :=
  h.read.improved h.short h.approx h.bias

theorem Valid.next (h : l.Valid J) (he : ∀ᶠ i in l.L, s.early i (J i)) :
    l.Valid (fun i => J i+1) := by
  have hs := h.reg.read
  have hc := h.reg.facts
  have hi := inside_next hs (h.mono fun _ hi => hi.2)
  have hs' := read_next hs he hi hc.2.1
  have hb := bias_next hs hs' hc.2.1
  have hr : l.Counts J bothRoots 1 true (-2) := rooted_second hs h.reg.short h.reg.approx hc.1 bothRoots
  have hp := hr.approx_next hs hs' hc.1 hb
  have g : l.Regular (fun i => J i+1) := by
    filter_upwards [h,hs',hp,hb.save (by decide : (-4:ℤ) < -1)] with i hi hi' hp hb
    exact s.regular_extend hi.1 hi' hb hp
  have hpair := Counts.close_pairs (rooted_first hs' g.short g.approx g.bias bothRoots) hs'
  exact g.and hpair

end Cut
end Triadic.Fine
