import Triadic.FirstCounts

/-! # Averaging over the two unspecified endpoints -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]

def endpointsAvg (V : Type) [Fintype V] [Nonempty V] (f : Map V → ℝ) :=
  mass {0,1} ∅ (fun _ => Classical.arbitrary V) f

theorem pair_sum (M : Edge V → ℝ) :
    endpointsAvg V (fun x => M (duo (x 0) (x 1))) = distinctPair M univ := by
  rw [endpointsAvg,pair_comm]
  have hh := pair_condition (ρ := fun _ : ℕ => Classical.arbitrary V)
    (R := ∅) (A := ∅) (a := 0) (b := 1) Subset.rfl (by decide) (by decide) (Local.const 1) M
  rw [mass_pin (by simp)] at hh
  simpa [unused] using hh

theorem pair_sum_diag (M : Edge V → ℝ) {z : ℝ} (hd : ∀ x, M (duo x x) = z) :
    endpointsAvg V (fun x => M (duo (x 0) (x 1))) = pairMean M - z / Fintype.card V := by
  rw [pair_sum]
  let ρ : Map V := fun _ => Classical.arbitrary V
  have hh : restrict ∅ ρ ∈ pinned ∅ ∅ ρ := by rw [full_pin (by simp)];simp
  have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : single (univ : Finset V) (fun _ => z) = z := by
    simp only [single,sum_const,nsmul_eq_mul,card_univ];field_simp
  simpa [unused,hd,he] using distinct_formula hh M

theorem eval_const (V : Type) [Fintype V] [Nonempty V] (a : ℝ) :
    endpointsAvg V (fun _ => a) = a - a / Fintype.card V := by
  have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : single (univ : Finset V) (fun _ => a) = a := by
    simp only [single,sum_const,nsmul_eq_mul,card_univ];field_simp
  simpa only [pairMean,he] using pair_sum_diag (fun _ : Edge V => a) (z := a) (fun _ => rfl)

end Triadic.Names
namespace Triadic.Fine
open Names

def mean {s : Tower} (F : Factor s) (i : ℕ) := endpointsAvg (s.V i) (F i)
def anyPins (s : Tower) : Pins s := fun i _ => Classical.arbitrary (s.V i)
def blank (s : Tower) : Ink s := fun _ _ _ => 0
def probes (s : Tower) (j : ℕ → ℕ) : Factor s := fun i => s.offers 0 1 i (j i)
def replies (s : Tower) (j : ℕ → ℕ) : Factor s :=
  fun i x => s.rawOdds i (j i) (x 0) (x 1)
def atEdge {s : Tower} (K : Kernel s) : Factor s := fun i x => K i (duo (x 0) (x 1))

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {d : ℤ} {F : Factor s} {t : Bool}

theorem on_mean (h : ∀ x : Pins s,
    (∀ᶠ i in l.L, x i ∈ pinned {0,1} ∅ (anyPins s i)) →
    l.Rate t d (fun i => F i (x i))) : l.Rate t d (mean F) :=
  mass_rate_le (empty_subset _) h

theorem mean_ne {x : Pins s} (hx : ∀ᶠ i in l.L, x i ∈ pinned {0,1} ∅ (anyPins s i)) :
    ∀ᶠ i in l.L, x i 0 ≠ x i 1 :=
  pin_ne hx (by decide) (by decide) (by decide)

theorem Pairing.to_mean
    (h : l.Pairing t d {0,1} ∅ (anyPins s) (words ∅ (blank s)) F) :
    l.Rate t d (mean F) :=
  Rate.of_eq h (Eventually.of_forall fun _ => mass_congr fun _ _ => by simp [words,word])

theorem average_B (s : Tower) (i j : ℕ) :
    endpointsAvg (s.V i) (fun x => s.B i j (duo (x 0) (x 1))) = s.x i j := by
  rw [pair_sum_diag _ (s.B_diag j),s.mean_B,zero_div,sub_zero]

theorem average_Z (s : Tower) (i j : ℕ) :
    endpointsAvg (s.V i) (fun x => s.Z i j (duo (x 0) (x 1))) =
      2*(s.data i).run.total j/s.t i^6 := by
  rw [pair_sum_diag _ (s.Z_diag j),full_mean (s.Z_diag j),s.card,zero_div,sub_zero]
  simp only [Tower.Z,← mul_sum,RoundPath.total]
  have ht := s.positive i
  field_simp
  ring

end Cut
end Triadic.Fine
