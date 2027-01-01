import Triadic.TriangleBase

/-! # Leading values of the marked triangle densities -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

variable {q : ℕ → ℕ}

theorem tri_BZZ (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.edges j) (s.innov k) (s.innov q)) (two.root/2) := by
  have hh := tri_ZXZ h p.swap hk hj hq ρ
  rw [triangle_turn] at hh
  have hc := wedge_noise h p.rotate hk hq ρ
  have ht : l.H (-4) (fun i => 1 / s.t i^2) := (Rate.const 1).div_t 2
  apply hh.replace (d := -4) _ (by decide)
  apply ((ht.mulR hc.rate).mulR hj.near.rate).soft.of_eq
  filter_upwards with i
  change Names.mass A ∅ (ρ i) _ - Names.mass A ∅ (ρ i) _ = _
  rw [wedgeMean,← mass_sub]
  have ht' := s.positive i
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity : s.t i^2 ≠ 0),
    one_mul,← mass_mul]
  refine mass_congr fun x _ => ?_
  simp only [words,word,solid,prod_singleton,Tower.edges,Tower.centered,Tower.X]
  rw [pair_comm a u,pair_comm a v]
  ring

theorem tri_BXZ (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.edges j) (s.centered k) (s.innov q)) two.root :=
  (page_X h p.last (hj.edge_time.single _) (single_spine h p hj.edge_time ρ)
    hk hq.Z.dated (tri_BZZ h p hj hk hq ρ)).change (by ring)

theorem tri_BZX (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.edges j) (s.innov k) (s.centered q)) two.root :=
  (page_Y h p.last (hj.edge_time.single _) (single_spine h p hj.edge_time ρ)
    hq hk.Z.dated (tri_BZZ h p hj hk hq ρ)).change (by ring)

theorem tri_BXX (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.edges j) (s.centered k) (s.centered q)) (3*two.root/2) :=
  (page_XX h p.last (hj.edge_time.single _) (single_spine h p hj.edge_time ρ)
    hk hq (tri_BZZ h p hj hk hq ρ)).change (by ring)

theorem tri_BBB (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.edges j) (s.edges k) (s.edges q))
      (two.root^3 + 3*two.root/2) :=
  (page_BB h p.last (hj.edge_time.single _) (single_spine h p hj.edge_time ρ)
    hk hq (edge_average h p hj (fun _ => rfl) ρ) (tri_BZZ h p hj hk hq ρ)).change (by ring)

theorem tri_ZBB (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.innov j) (s.edges k) (s.edges q)) two.root :=
  (page_BB h p.last (hj.Z.dated.single _) (single_spine h p hj.Z.dated ρ)
    hk hq (edge_centre h p hj.Z ρ) (tri_ZZZ h p hj hk hq ρ)).change (by ring)

end Cut
end Triadic.Fine
