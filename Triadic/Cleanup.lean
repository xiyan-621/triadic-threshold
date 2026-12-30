import Triadic.FinishLayer

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n r t h ε s : ℝ}
  {S T U : Cert V} {B : Finset V}

theorem clique_after (hd : Dense A n r S B) (hn : 16 ≤ n) (hr : 16 ≤ r)
    (ht : t ≤ n/128) (hstop : √n/4 ≤ r)
    (h₁ : High A t S T) (h₂ : High A t (S ∪ T) U) : Clique A (S ∪ T ∪ U) B := by
  have h0 : 0 ≤ n := by linarith
  have hb : t ≤ r^2/8 := by
    nlinarith [sq_sqrt h0,pow_le_pow_left₀ (by positivity) hstop 2]
  intro x hx y hy hxy
  obtain ⟨Z,hD,hz,hgood⟩ := hd.reserve hn hr hx hy hxy
  apply h₂ x y hxy
  refine le_trans (show t ≤ (Z.card:ℝ) by linarith) (Nat.cast_le.mpr (card_le_card ?_))
  intro z hz'
  refine mem_common.mpr ⟨disjoint_right.mp hD hz',fun a ha => ?_⟩
  exact h₁ a z (fun eq => disjoint_right.mp hD hz' (eq ▸ ha)) (hb.trans ((hgood z hz').2 a ha))

theorem all_after (hs : Rich A t B S) (hn : 16 ≤ n) (ht : t ≤ n/128)
    (hb : 3*n/4 ≤ (B.card:ℝ)) (h₁ : High A t S T) (h₂ : High A t (S ∪ T) U) :
    Propagates (V := V) A ↑(S ∪ T ∪ U) := by
  apply propagates_iff.mpr
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
  apply h₂ x y hxy
  let Z := B \ ({x,y} : Edge V)
  have hz : t ≤ (Z.card:ℝ) := by
    have h : (B.card:ℝ) ≤ (Z.card:ℝ) + (({x,y} : Edge V).card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    rw [card_pair hxy] at h
    push_cast at h
    linarith
  refine le_trans hz (Nat.cast_le.mpr (card_le_card ?_))
  intro z hz'
  obtain ⟨hzB,hze⟩ := mem_sdiff.mp hz'
  refine mem_common.mpr ⟨hze,fun a ha => ?_⟩
  have haz : a ≠ z := fun eq => hze (eq ▸ ha)
  exact h₁ a z haz (hs a z hzB haz)

/-- Numeric assumptions common to all five cleanup layers. -/
structure Ready (A : Palette) (n h ε : ℝ) : Prop where
  hk : 2 ≤ A.k
  hn : 16 ≤ n
  hh : 0 < h
  he : 0 < ε
  hp : h/√n ≤ 1
  small : h/8*√n ≤ n/128
  enough : (A.k:ℝ) ≤ h/16*√n
  edges : n^2 * exp (-(highRate A h*√n)) ≤ ε
  seeds : n^2 * exp (-(h/8*√n)) ≤ ε

theorem Ready.high_step (R : Ready A n h ε) (hn' : (Fintype.card V:ℝ) ≤ n)
    (m : ℝ) (hm : 0 ≤ m) (hl : (m+1)*(h/√n) ≤ s) (hs : s ≤ 1)
    (good : ∀ T, High A (h/8*√n) S T → future A (S ∪ T) (m*(h/√n)) ≤ m*ε) :
    future A S s ≤ (m+1)*ε := by
  have hh := R.hh
  have hn := R.hn
  have he := R.he
  rw [add_mul,one_mul,add_comm]
  exact future_step (High A (h/8*√n) S) (by positivity) (by positivity) (by linarith)
    hs (by positivity) ((high_bound S R.hk hh (by linarith) hn' R.enough R.hp).trans R.edges)
    good

theorem cleanup (R : Ready A n h ε) (hn' : (Fintype.card V:ℝ) ≤ n)
    (hr : Large A r) (hstop : √n/4 ≤ r) (hc : Core A n r S)
    (hl : 5*(h/√n) ≤ s) (hs : s ≤ 1) :
    future A S s ≤ 5*ε := by
  obtain ⟨B,hB⟩ := hc
  have hh := R.hh
  have he := R.he
  have hn := R.hn
  have hb := hB.big (by linarith) (by linarith [hr.1])
  have hcost : 5*(h/√n) ≤ 1 := hl.trans hs
  have hp : 0 ≤ h/√n := by positivity
  rw [show (5:ℝ) = 4+1 by norm_num]
  refine R.high_step hn' 4 (by norm_num) (by linarith) hs ?_
  intro T ht
  rw [show (4:ℝ) = 3+1 by norm_num]
  refine R.high_step hn' 3 (by norm_num) (by linarith) (by linarith) ?_
  intro U hu
  have hcl := clique_after hB hn hr.1 R.small hstop ht hu
  have hseed := (seed_bound hcl hn hb hn' hh R.hp).trans R.seeds
  rw [show 3*ε = ε + 2*ε by ring]
  refine future_step (fun W => Rich A (h/8*√n) B (S ∪ T ∪ U ∪ W)) hp
    (q := 2*(h/√n)) (by positivity) (by linarith) (by linarith) (by positivity) hseed ?_
  intro W hw
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine R.high_step hn' 1 (by norm_num) (by linarith) (by linarith) ?_
  intro X hx
  refine le_trans (R.high_step hn' 0 le_rfl (by linarith) (by linarith) ?_) (by linarith)
  intro Y hy
  rw [future_done (all_after hw hn R.small hb hx hy),zero_mul]

end Triadic
