import Triadic.Degrees

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S : Cert V}
  {G : Graph V} {p s b R L D : ℝ} {x : V} {Y Z : Finset V}

theorem cross_floor (G : Graph V) {z : ℝ}
    (h : ∀ x ∈ Y, z ≤ ((row G x ∩ Z).card:ℝ)) :
    z*Y.card ≤ crossCount G Y Z := by
  calc
    _ = ∑ _ ∈ Y, z := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum h

theorem cross_some (G : Graph V) {z : ℝ}
    (hn : Y.Nonempty) (hl : z*Y.card ≤ crossCount G Y Z) :
    ∃ x ∈ Y, z ≤ ((row G x ∩ Z).card:ℝ) := by
  refine exists_le_of_sum_le (f := fun _ => z) hn ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact hl

theorem no_large_cut (h : GapConstants A b R L D)
    (t : GapScale A b L D s) {d e z : ℝ}
    (hd : d ≤ D*s) (hz : s^2/4 ≤ z) (he : b*s*z ≤ e)
    (hu : 8*b*R*(e-L*z) ≤ s*(d+s)) : False := by
  have hs := lt_of_lt_of_le one_pos t.one
  have hb := h.pos
  have hr := h.slope
  have hz' := (show 0 ≤ s^2/4 by positivity).trans hz
  have hl : b*s/2*(s^2/4) ≤ e-L*z := by
    have h₁ := mul_le_mul_of_nonneg_right t.cut hz'
    have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ b*s/2 by positivity)
    linarith only [he,h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*b*R by positivity),
    mul_le_mul_of_nonneg_right h.gain (show 0 ≤ s^3 by positivity),hu,
    mul_le_mul_of_nonneg_left hd hs.le,mul_lt_mul_of_pos_right t.sep (sq_pos_of_pos hs)]

theorem large_high_complete (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (t : GapScale A b L D s) (hn : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 16*b ≤ p*s) (hc : Controlled A p s (graph A S))
    (he : Expands b s (graph A S)) (hm : s^2/3 ≤ ((high s (graph A S)).card:ℝ)) :
    graph A S = allPairs V := by
  let G := graph A S
  let H := high s G
  have hs := lt_of_lt_of_le one_pos t.one
  have hAll : ∀ x : V, x ∈ H := by
    intro w
    by_contra hw
    have hl : ((Hᶜ).card:ℝ) ≤ 2*s^2/3 := by
      rw [cast_compl]
      change _ ≤ (H.card:ℝ) at hm
      linarith
    have ha := he Hᶜ hl
    rw [compl_compl] at ha
    obtain ⟨x,hx,hx'⟩ := cross_some G ⟨w,mem_compl.mpr hw⟩ ha
    have hx₀ : x ∉ H := mem_compl.mp hx
    let X := row G x
    let Z := H \ X
    have hd : (X.card:ℝ) ≤ D*s := low_degree hk h t hn hp hc he hx₀
    have hz : s^2/4 ≤ (Z.card:ℝ) := by
      have hv : (H.card:ℝ) ≤ (Z.card:ℝ) + X.card := by
        exact_mod_cast (card_le_card_sdiff_add_card (s := H) (t := X))
      change _ ≤ (H.card:ℝ) at hm
      linarith only [hm,hv,hd,mul_le_mul_of_nonneg_right t.large hs.le]
    have hsub : Z ⊆ vacant G x := by
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      exact mem_vacant.mpr ⟨fun heq => hx₀ (heq ▸ hy),hy'⟩
    have hc' : b*s*Z.card ≤ crossCount G Z X := by
      refine cross_floor _ fun y hy => le_trans hx' (Nat.cast_le.mpr (card_le_card ?_))
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      have hne : y ≠ z := fun h => hy' (h.symm ▸ hz)
      exact mem_inter.mpr ⟨high_pair hk h t hn hp hc hy hz' hne,hz⟩
    exact no_large_cut h t hd hz hc'
      (supply_bound hk h.slope h.limit h.offset hs h.pos hp hc hsub)
  ext e
  refine ⟨fun a => mem_allPairs.mpr (graph_sound A S _ a),fun a => ?_⟩
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp (mem_allPairs.mp a)
  exact mem_row.mp (high_pair hk h t hn hp hc (hAll x) (hAll y) hne)

end Triadic
