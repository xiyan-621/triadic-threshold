import Triadic.TwoPageMean

/-! # Integrating the response with a marked root pair -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

abbrev baseFour : SetOf := {3,2,0,1}

theorem two_site : ForkAt baseThree 0 1 2 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem four_site : ForkAt baseFour 0 1 2 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

def testedOffers {s : Tower} (K : Kernel s) (j : ℕ → ℕ) :=
  mean (fun i x => atEdge K i x * probes s j i x)

namespace Tower
variable (s : Tower) {i : ℕ}

theorem distinct_paths (j : ℕ) (x y : s.V i) (D : Finset (s.V i)) :
    twin D (path (s.B i j) x y) (path (s.B i j) x y) =
      single D (path (s.B i j) x y) * (single D (path (s.B i j) x y) - 1) := by
  have he (z : s.V i) : path (s.B i j) x y z * path (s.B i j) x y z =
      path (s.B i j) x y z * (Fintype.card (s.V i) : ℝ) := by
    rcases s.path_binary i j x y z with h|h <;> rw [h]
    ring
  rw [twin_id]
  simp only [he,single_mul,mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (s.V i) : ℝ) ≠ 0)]
  ring

theorem root_offer (j : ℕ) (x : Map (s.V i)) :
    s.offers 0 1 i j x = 1 + 2 * s.remaining bothRoots 0 1 i j x +
      (1/2) * twin (unused bothRoots x) (path (s.B i j) (x 0) (x 1))
        (path (s.B i j) (x 0) (x 1)) := by
  rw [offers,s.common_eq,cone,bothRoots,remaining,unused_pair,s.distinct_paths,bookCount]
  ring

theorem spine_mean (K : Kernel s) (j : ℕ → ℕ) (i : ℕ) :
    testedOffers K j i = mean (atEdge K) i +
      2*triangleMean baseThree 0 1 2 (anyPins s) K (s.edges j) (s.edges j) i +
      (1/2)*bookMean baseFour 0 1 2 3 (anyPins s) K (s.edges j) (s.edges j) i := by
  let ρ := anyPins s i
  have u : 0 ∈ bothRoots := by decide
  have v : 1 ∈ bothRoots := by decide
  have a : 2 ∉ bothRoots := by decide
  have b : 3 ∉ insert 2 bothRoots := by decide
  have hl : Local bothRoots (atEdge K i) := Local.eval u v (fun x y => K i (duo x y))
  have h₁ := fill_path (ρ := ρ) (empty_subset _) a u v hl (s.B i (j i))
  have h₂ := fill_square (ρ := ρ) (empty_subset _) a b u v hl (s.B i (j i))
  have h₃ : testedOffers K j i =
      Names.mass bothRoots ∅ ρ (atEdge K i) +
      2*Names.mass baseThree ∅ ρ (fun x => atEdge K i x * path (s.B i (j i)) (x 0) (x 1) (x 2)) +
      (1/2)*Names.mass baseFour ∅ ρ (fun x => atEdge K i x *
        (path (s.B i (j i)) (x 0) (x 1) (x 2) * path (s.B i (j i)) (x 0) (x 1) (x 3))) := by
    rw [← h₁,← h₂,← mass_smul,← mass_smul,← mass_add,← mass_add]
    refine mass_congr fun x _ => ?_
    dsimp only [probes]
    rw [s.root_offer,remaining]
    ring
  rw [h₃]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (2 * ·) ?_))
    (congrArg (1/2 * ·) ?_)
  · apply mass_congr
    intro x _
    simp only [words,word,solid,prod_singleton,edges,atEdge,edge_duo,path,mul_assoc]
  apply mass_congr
  intro x _
  dsimp only [words]
  rw [tri_word four_site]
  simp only [edges,atEdge,edge_duo,path,mul_assoc]

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem innovation_mean (h : l.Regular J) (hj : l.Timed J ε j) (hk : l.Timed J ε k) :
    l.Near ε (testedOffers (s.innov k) j) (3*two.root + two.root^3) := by
  have h₀ : l.Near ε (mean (atEdge (s.innov k))) 0 := by
    apply (hj.near.prec.small ((h.read.past hk.le).scalar.up (by decide : (-6:ℤ) ≤ -2))).of_eq
    exact Eventually.of_forall fun i => average_Z s i _
  have h₁ := tri_ZBB h two_site hk hj hj (anyPins s)
  have h₂ := book_ZBB h four_site (by decide : 3 ∈ baseFour) (by decide) hk hj (anyPins s)
  apply (((h₀.add (h₁.scale 2)).add (h₂.scale (1/2))).change
    (b := 3*two.root + two.root^3) (by ring)).of_eq
  exact Eventually.of_forall (s.spine_mean _ _)

end Cut
end Triadic.Fine
