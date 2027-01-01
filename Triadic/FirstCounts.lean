import Triadic.RoughInsert

/-! # Bootstrapping the averaged errors with the centering identity -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names

variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {R : SetOf} {k : ℕ} {d : ℤ}

def SmallBias (l : Cut s) (J : ℕ → ℕ) (d : ℤ) :=
  ∀ j : ℕ → ℕ, l.Below (fun i => j i+1) J → l.O d (fun i => s.bias i (j i))

theorem ordinary (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hk : 0 < k) (hd : -4 ≤ d) (hg : -2*(k:ℤ) ≤ d)
    (hx : l.SmallBias J d) : l.Counts J R k true d := by
  refine transfer hs hp ht ⟨fun _ => ⟨hd,hg⟩,by simp⟩ ?_
  intro A B u v m j H hm hj ρ
  have h₁ := (rough_insert hs hk H hm hj ρ).up hd
  have h₂ : l.Pairing true d A R ρ (words (without B u v) m) (fun i _ => s.bias i (j i)) :=
    pair_direct hs H.roots H.basic.dom H.basic.ok.tame (hm.major hs) (fun _ _ => hx j hj)
  exact (h₁.add h₂).congr (Eventually.of_forall fun _ _ _ => (sub_add_cancel _ _).symm)

theorem upgrade_counts (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hk : 0 < k) (hd : -4 ≤ d+d) (hg : -2*(k:ℤ) ≤ d+d)
    (hx : l.SmallBias J d) (h₀ : l.Counts J ∅ k true d) :
    l.Counts J ∅ k true (d+d) := by
  refine transfer hs hp ht ⟨fun _ => ⟨hd,hg⟩,by simp⟩ ?_
  intro A B u v m j H hm hj ρ
  have p := H.basic
  have hne : (without B u v).Nonempty := by
    have hu : u ∈ pts (without B u v) := H.held.resolve_left (not_mem_empty _)
    obtain ⟨e,he,_⟩ := mem_pts.mp hu
    exact ⟨e,he⟩
  have h₁ := (rough_insert hs hk H hm hj ρ).up hd
  have hr : l.O d (avgPins A ∅ ρ (words (without B u v) m)) :=
    h₀ p.roots p.dom ⟨p.ok,by simp⟩ hne hm ρ
  exact (h₁.add (Pairing.constant hr (hx j hj))).congr
    (Eventually.of_forall fun _ _ _ => (sub_add_cancel _ _).symm)

theorem rooted_first (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hx : l.SmallBias J (-1)) (R : SetOf) : l.Counts J R 1 true (-1) :=
  ordinary hs ht hp (by decide) (by decide) (by decide) hx

theorem rooted_second (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hx : l.SmallBias J (-2)) (R : SetOf) : l.Counts J R 1 true (-2) :=
  ordinary hs ht hp (by decide) (by decide) (by decide) hx

theorem initial_counts (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hx : l.SmallBias J (-1)) : l.Counts J ∅ 2 true (-2) :=
  upgrade_counts hs ht hp (k := 2) (by decide) (by decide) (by decide) hx
    (ordinary hs ht hp (by decide) (by decide) (by decide) hx)

theorem improved_counts (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hx : l.SmallBias J (-2)) : l.Counts J ∅ 2 true (-4) :=
  upgrade_counts hs ht hp (k := 2) (by decide) (by decide) (by decide) hx
    (ordinary hs ht hp (by decide) (by decide) (by decide) hx)

end Triadic.Fine.Cut
