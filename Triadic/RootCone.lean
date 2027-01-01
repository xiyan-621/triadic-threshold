import Triadic.Fill

/-! # Uniform estimates for a two-step path with both endpoints prescribed -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type}

def endpoints (x y : V) : Map V := fun i => if i = 0 then x else y

theorem endpoints_inj {x y : V} (h : x ≠ y) :
    Set.InjOn (endpoints x y) (↑({0,1} : SetOf)) := by
  intro i hi j hj he
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all [endpoints,Ne.symm h]

variable [Fintype V] [Nonempty V] {x y : V}

omit [Nonempty V] in
theorem unused_pair (ξ : Map V) (u v : ℕ) :
    unused {u,v} ξ = freePair (ξ u) (ξ v) := by simp [unused,freePair,duo]

theorem cone_eq (h : x ≠ y) (m : Edge V → ℝ) :
    cone m x y = density {2,0,1} {0,1} (page 0 1 2) (endpoints x y) (fun _ => m) := by
  have he := fill_path (ρ := endpoints x y) (R := {0,1}) (A := {0,1})
    (a := 2) (u := 0) (v := 1) Subset.rfl (by decide) (by decide) (by decide)
    (Local.const 1) m
  rw [mass_pin (endpoints_inj h),unused_pair,restrict_in (by decide : 0 ∈ ({0,1} : SetOf)),
    restrict_in (by decide : 1 ∈ ({0,1} : SetOf)),one_mul] at he
  refine he.trans (mass_congr fun ξ _ => ?_)
  rw [one_mul,word_page (by decide : (0:ℕ) ≠ 1) (by decide : (0:ℕ) ≠ 2)]

theorem page_can : Can {0,1} (page 0 1 2) := by
  have hh := (empty_slack {0,1}).can.page_add (u := 0) (v := 1) (a := 2)
    (by decide) (by decide) (by simp) (by decide)
  rwa [empty_union] at hh

end Triadic.Names

namespace Triadic.Fine
open Names
abbrev Point (s : Tower) := ∀ i, s.V i
abbrev Kernel (s : Tower) := ∀ i, Edge (s.V i) → ℝ

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {x y : Point s}
  {M : Kernel s}

def Below (l : Cut s) (j J : ℕ → ℕ) := ∀ᶠ i in l.L, j i ≤ J i

def Major (l : Cut s) (J : ℕ → ℕ) (M : Kernel s) :=
  ∀ᶠ i in l.L, ∀ e, |M i e| ≤ s.env i (J i) e

theorem Readable.majorZ (h : l.Readable J) (hj : l.Below j J) :
    l.Major J (fun i => s.Z i (j i)) :=
  (h.and hj).mono fun _ hi => s.env_Z hi.1.2.1 hi.2

theorem Readable.majorX (h : l.Readable J) (hj : l.Below j J) :
    l.Major J (fun i => s.X i (j i)) :=
  (h.and hj).mono fun _ hi => s.env_X hi.1 hi.2

theorem Readable.majorB (h : l.Readable J) (hj : l.Below j J) :
    l.Major J (fun i => s.B i (j i)) := by
  filter_upwards [h,hj] with i hi hij
  intro e
  rw [abs_of_nonneg (s.B_nonneg _ _)]
  linarith only [s.env_big hi.2.1 hij e,s.reserve_pos,s.cap_pos i]

theorem Readable.majorV (h : l.Readable J) : l.Major J (fun i => s.env i (J i)) :=
  h.mono fun _ hi e => (abs_of_nonneg (zero_le_one.trans (s.env_one hi.2.1 e))).le

theorem Major.uniform (h : l.Major J M) :
    ∀ᶠ i in l.L, ∀ e, |M i e| ≤ 2*s.t i^2 := by
  have hh : ∀ᶠ i in l.L, |s.pad i| ≤ s.v i ^ (4:ℤ) := l.pad_rate.save (by decide)
  filter_upwards [h,hh] with i hi hp
  intro e
  have hw := s.W_nonneg (J i) e
  unfold Tower.W at hw
  rw [show s.v i ^ (4:ℤ) = s.t i^2 by
    change s.v i ^ (4:ℕ) = _
    rw [← s.v_sq];ring] at hp
  refine (hi e).trans ?_
  unfold Tower.env
  linarith only [hw,(abs_le.mp hp).2,s.B_le (J i) e]

theorem Major.cone_bound (h : l.Major J M) (hs : l.Readable J) (hxy : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O 0 (fun i => cone (M i) (x i) (y i)) := by
  have hh := directed_bound hs (R := {0,1}) (A := {2,0,1}) (B := page 0 1 2)
    (by rw [page_pts];decide) (by decide) page_can (fun i => endpoints (x i) (y i))
  apply hh.of_le
  filter_upwards [h,hxy] with i hi hne
  rw [cone_eq hne]
  exact (density_le (n := s.vault J i) (fun _ _ _ _ => hi _)).trans (le_abs_self _)

end Cut
end Triadic.Fine
