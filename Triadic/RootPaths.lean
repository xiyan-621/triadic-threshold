import Triadic.TwoRoots

/-! # Removing a mixed two-step path when the root pair is missing -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower) {i : ℕ}

theorem B_miss {k j : ℕ} {e : Edge (s.V i)} (h : e ∉ s.G i j) (hk : k ≤ j) :
    s.B i k e = 0 := by
  have he : e ∉ s.G i k := fun h' => h (s.increasing i hk h')
  simp [B,A,he]

theorem vanish_page {x y : s.V i} {k : ℕ} {ξ : Map (s.V i)}
    (hx : ξ ∈ pinned baseThree bothRoots (endpoints x y))
    {u v : ℕ} (ha : baseThree \ {u,2} = {v})
    (h : s.B i k (duo (ξ u) (ξ v)) = 0) (hu : u ∈ baseThree) :
    s.common i k (ξ u) (ξ 2) = s.remaining baseThree u 2 i k ξ := by
  rw [s.remaining_eq hx hu (by decide) k,ha,sum_singleton,piece,path,h]
  simp

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {x y : Point s}

theorem Counts.common (hc : l.Counts J bothRoots 1 true (-2)) (hs : l.Readable J)
    (hb : l.SmallBias J (-2)) (hxy : ∀ᶠ i in l.L, x i ≠ y i)
    (hmiss : ∀ᶠ i in l.L, duo (x i) (y i) ∉ s.G i (J i)) :
    l.O (-2) (fun i => s.common i (J i) (x i) (y i) - s.x i (J i)^2 -
      cone (s.Z i (J i)) (x i) (y i)) := by
  let ρ : Pins s := fun i => endpoints (x i) (y i)
  have p := leg_page (by decide : 0 ∈ bothRoots) (by decide : 1 ∈ bothRoots) (by decide)
  have q := leg_page (by decide : 1 ∈ bothRoots) (by decide : 0 ∈ bothRoots) (by decide)
  have h₀ := hc.pair_diff hs hb p (l.leg_X J (by decide)) ρ (.inr page_can)
    (by
      filter_upwards [hmiss] with i hi
      intro k hk ξ hξ
      apply s.vanish_page hξ (v := 1) (by decide) _ (by decide)
      rw [(pinned_iff.mp hξ).2 0 (by decide),(pinned_iff.mp hξ).2 1 (by decide)]
      exact s.B_miss hi hk)
  have h₁ := hc.pair_diff hs hb q (l.leg_Z J _) ρ
    (by rw [show insert ({1,2}:Edge ℕ) (legEdge 0) = page 0 1 2 by decide]; exact .inr page_can)
    (by
      filter_upwards [hmiss] with i hi
      intro k hk ξ hξ
      apply s.vanish_page hξ (v := 0) (by decide) _ (by decide)
      rw [(pinned_iff.mp hξ).2 0 (by decide),(pinned_iff.mp hξ).2 1 (by decide),duo_swap]
      exact s.B_miss hi hk)
  have h₂ := hc p.roots p.dom ⟨p.ok,by simp⟩ (singleton_nonempty _) (l.leg_X J (by decide)) ρ
  have h₃ := hc q.roots q.dom ⟨q.ok,by simp⟩ (singleton_nonempty _) (l.leg_X J (by decide)) ρ
  have h₄ := l.unit_volume (ρ := ρ) p.roots (hxy.mono fun _ hi => endpoints_inj hi)
  have hx := (hs.x_bound Below.refl).soft
  apply (((Rate.add h₀ h₁).add (hx.mulL (h₂.add h₃))).add
    ((hx.pow 2).mulL (h₄.soft.up (by decide)))).of_eq
  filter_upwards [hxy] with i hi
  rw [s.common_eq,cone_eq hi,cone_eq hi]
  change Names.mass baseThree bothRoots (ρ i) _ - _ - Names.mass baseThree bothRoots (ρ i) _ =
    (Names.mass baseThree bothRoots (ρ i) _ + Names.mass baseThree bothRoots (ρ i) _ +
      s.x i (J i)*(Names.mass baseThree bothRoots (ρ i) _ + Names.mass baseThree bothRoots (ρ i) _)) +
      s.x i (J i)^2 * (Names.mass baseThree bothRoots (ρ i) _ - 1)
  rw [sub_right_comm,← mass_sub,mul_sub,mul_one,← add_sub_assoc,sub_left_inj,
    ← mass_smul,← mass_add,← mass_add,← mass_smul,← mass_add,← mass_add]
  apply mass_congr
  intro z _
  simp only [word_page (by decide : (0:ℕ) ≠ 1) (by decide : (0:ℕ) ≠ 2),words,legEdge,
    show ∀ (m : Marks (s.V i)) (u : ℕ), word {{u,2}} m z =
      m {u,2} (duo (z u) (z 2)) from fun m u => by rw [word,prod_singleton,edge_duo],
    Tower.X,path]
  ring

end Cut
end Triadic.Fine
