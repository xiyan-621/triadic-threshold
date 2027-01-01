import Triadic.Domination

/-! # Conditioning on a small set of endpoints

When newly fixed vertices absorb two edges each, the loss in the signed
estimate is entirely offset by the drop in the number of edge factors.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names Corners
variable {R S U : SetOf} {B D E H : Edges} {w : Edge ℕ → ℕ}
  {n k : ℕ}

def Wide (S : SetOf) (B : Edges) (n : ℕ) :=
  ∃ D w, Orientation (pts B \ S) B D w ∧ grade (pts B \ S) B D ≤ -24*(n:ℤ)

theorem wide_of_can (ho : Can R B) (hg : 12*(n:ℤ) ≤ credit R B) : Wide R B n := by
  obtain ⟨w,hw⟩ := ho
  refine ⟨B,w,hw.orient,?_⟩
  unfold grade
  unfold credit at hg
  omega

theorem restrict_charge (ho : Orientation (pts B \ S) B D w) (hs : S ⊆ U)
    (hh : H ⊆ B) (he : pts (B \ H) ⊆ U) :
    ∃ D', Orientation (pts H \ U) H D' w ∧
      D.card ≤ D'.card + 2*(U \ S).card := by
  let D' := D.filter fun e => w e ∉ U
  have hD (e) (he' : e ∈ D') : e ∈ D := (mem_filter.mp he').1
  have hH : D' ⊆ H := by
    intro e he'
    by_contra hn
    exact (mem_filter.mp he').2 (he (pts_edge
      (mem_sdiff.mpr ⟨ho.sub (hD e he'),hn⟩) (ho.endpoint e (hD e he'))))
  refine ⟨D',⟨hH,fun e h => mem_sdiff.mpr
    ⟨pts_edge (hH h) (ho.endpoint e (hD e h)),(mem_filter.mp h).2⟩,
    fun e h => ho.endpoint e (hD e h),fun a ha => ?_⟩,?_⟩
  · exact (freq_mono (filter_subset _ _) w a).trans (ho.cap a
      (mem_sdiff.mpr ⟨pts_mono hh (mem_sdiff.mp ha).1,
        fun h => (mem_sdiff.mp ha).2 (hs h)⟩))
  let Q := D \ D'
  have hQ : ∀ e ∈ Q, w e ∈ U \ S := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨by_contra fun hn => h₂ (mem_filter.mpr ⟨h₁,hn⟩),
      (mem_sdiff.mp (ho.atFree e h₁)).2⟩
  have h₁ : ∑ x ∈ U \ S, freq Q w x = Q.card := by
    simpa [freq_eq] using sum_fiberwise_of_maps_to hQ (fun _ => (1:ℕ))
  have h₂ : Q.card ≤ 2*(U \ S).card := by
    rw [← h₁]
    apply (sum_le_sum (g := fun _ => 2) ?_).trans (by simp [mul_comm])
    intro a _
    by_cases hx : a ∈ pts B \ S
    · exact (freq_mono (show Q ⊆ D from sdiff_subset) w a).trans (ho.cap a hx)
    have hz : Q.filter (fun e => w e = a) = ∅ := by
      refine eq_empty_iff_forall_not_mem.mpr fun e hf => ?_
      obtain ⟨hq,ha⟩ := mem_filter.mp hf
      exact hx (ha ▸ ho.atFree e (mem_sdiff.mp hq).1)
    simp [freq_eq,hz]
  have hc := card_sdiff_add_card_eq_card (show D' ⊆ D from filter_subset _ _)
  unfold Q at h₂
  omega

theorem Wide.pin (h : Wide S B n) (hs : S ⊆ U) (hh : H ⊆ B)
    (he : pts (B \ H) ⊆ U)
    (hk : 2*(U \ S).card + 6*k + H.card ≤ 6*n + B.card) :
    Wide U H k := by
  obtain ⟨D,w,ho,hg⟩ := h
  obtain ⟨D',ho',hd⟩ := restrict_charge ho hs hh he
  have hp : pts B \ S ⊆ (pts H \ U) ∪ (U \ S) := by
    intro a ha
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    by_cases hu : a ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hna⟩)
    obtain ⟨e,hb,he'⟩ := mem_pts.mp ha
    have hH : e ∈ H := by_contra fun h => hu (he (pts_edge (mem_sdiff.mpr ⟨hb,h⟩) he'))
    exact mem_union_left _ (mem_sdiff.mpr ⟨pts_edge hH he',hu⟩)
  have hc := (card_le_card hp).trans (card_union_le _ _)
  refine ⟨D',w,ho',?_⟩
  unfold grade at *
  omega

end Triadic.Fine
