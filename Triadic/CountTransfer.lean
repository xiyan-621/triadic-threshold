import Triadic.Switch

/-!
# Reducing mixed centred counts to a local insertion estimate

There are two inductions. A new nonempty page raises the credit unless
it is an exchange of leaves. At fixed credit a noise term removes one
of the possible centred edges. The leaf term uses the time recurrence.
-/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R : SetOf} {B U : Edges}
  {k : ℕ} {t : Bool} {d : ℤ}

theorem fixed_count (hs : l.Readable J) (ht : l.ShortTail J) (hg : Target R k t d)
    (hc : l.Clears J R k t d) (h : l.Above J R k t d (credit R B))
    (hr : R ⊆ A) (hb : pts B ⊆ A) (H : Level R B k t) (hne : B.Nonempty)
    (U : Edges) : l.Fixed J A R B U t d := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro m hm ρ
    by_cases hz : ∀ e ∈ B, l.ObservedZ J m e
    · exact pure_count hs hg hr hb H hne hz ρ
    push_neg at hz
    obtain ⟨e,he,he'⟩ := hz
    obtain ⟨hu,hl,hx⟩ := (hm _ he).resolve_left he'
    have h₀ := ih _ (erase_ssubset hu)
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (H.sound _ he)
    by_cases h₁ : Held R (without B u v) u
    · exact advance hs ht hc h ⟨hr,hb,H,he,hl,h₁⟩ h₀ hm hx ρ
    by_cases h₂ : Held R (without B u v) v
    · rw [without,pair_comm u v] at h₂
      rw [pair_comm u v] at he hl h₀ hx
      exact advance hs ht hc h (u := v) (v := u) ⟨hr,hb,H,he,hl,h₂⟩ h₀ hm hx ρ
    exact (isolated_X hs hr hb H.tame (hm.major hs) he huv h₁ h₂ hx ρ).hard
      (by have := hg.range;omega) |>.any

theorem transfer (hs : l.Readable J) (hp : l.Approx J) (ht : l.ShortTail J)
    (hg : Target R k t d) (hc : l.Clears J R k t d) : l.Counts J R k t d := by
  have step : ∀ q : ℕ, ∀ {A : SetOf} {B : Edges}, R ⊆ A → pts B ⊆ A →
      Level R B k t → B.Nonempty → 84 ≤ credit R B + q → l.Fixed J A R B B t d := by
    intro q
    induction q with
    | zero =>
      intro A B hr hb H _ hh m hm ρ
      exact large_count hs hp hg hr hb H (by omega) hm ρ
    | succ q ih =>
      intro A B hr hb H hne hh
      apply fixed_count hs ht hg hc _ hr hb H hne
      intro A' D m hr' hd H' hi hm ρ
      have hn : D.Nonempty := by
        by_contra hx
        have h₁ := H.bound B Subset.rfl hne
        have hh₀ : credit R ∅ = 0 := by
          rw [credit,show pts (∅ : Edges) = ∅ by ext;simp]
          simp
        rw [not_nonempty_iff_eq_empty.mp hx,hh₀] at hi
        omega
      exact ih hr' hd H' hn (by omega) m hm ρ
  intro A B m hr hb H hne hm ρ
  exact step 84 hr hb H hne (by have := H.bound B Subset.rfl hne;omega) m hm ρ

end Triadic.Fine.Cut
