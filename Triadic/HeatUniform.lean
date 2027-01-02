import Triadic.HeatPrice
import Mathlib.Topology.Sequences

/-! # Uniform error control away from the terminal variance -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

theorem limit_close {x : ℝ} {f g e : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ i, |g i-f i| ≤ e i) : Tendsto g atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun i => f i-e i) atTop (𝓝 x) by simpa using h.sub he)
    (show Tendsto (fun i => f i+e i) atTop (𝓝 x) by simpa using h.add he)
  · intro i; dsimp only; linarith only [(abs_le.mp (hb i)).1]
  intro i; dsimp only; linarith only [(abs_le.mp (hb i)).2]

def Accurate (a d R B ε : ℝ) : Prop :=
  ∀ r x p w y u v s : ℝ, d ≤ r → r ≤ R → |x| ≤ B →
    |p-0| ≤ ε → |w-1| ≤ ε → |y-x| ≤ ε → |u-x| ≤ ε → |v-x| ≤ ε → |s-r| ≤ ε →
    w^2*(p/(1-p)*curvature a r y + curvature a r u) ≤ curvature a s v + a

theorem accurate {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (R B : ℝ) :
    ∃ ε, 0 < ε ∧ Accurate a d R B ε := by
  by_contra! hn
  unfold Accurate at hn
  push_neg at hn
  let e : ℕ → ℝ := fun i => 1 / ((i:ℝ)+1)
  have hbad (i : ℕ) := hn (e i) (by dsimp [e];positivity)
  choose r x p w y u v s hr hR hB hp hw hy hu hv hs hgt using hbad
  obtain ⟨⟨r₀,x₀⟩,h₀,φ,hφ,hl⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (x := fun i => (r i,x i))
      (fun i => show (r i,x i) ∈ Icc d R ×ˢ Icc (-B) B from
        ⟨⟨hr i,hR i⟩,abs_le.mp (hB i)⟩)
  have hr₀ : 0 < r₀ := hd.trans_le h₀.1.1
  have tr : Tendsto (r ∘ φ) atTop (𝓝 r₀) := hl.fst_nhds
  have tx : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hl.snd_nhds
  have te : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have tp : Tendsto (p ∘ φ) atTop (𝓝 0) :=
    limit_close tendsto_const_nhds te fun i => hp (φ i)
  have tw : Tendsto (w ∘ φ) atTop (𝓝 1) :=
    limit_close tendsto_const_nhds te fun i => hw (φ i)
  have ty : Tendsto (y ∘ φ) atTop (𝓝 x₀) := limit_close tx te fun i => hy (φ i)
  have tu : Tendsto (u ∘ φ) atTop (𝓝 x₀) := limit_close tx te fun i => hu (φ i)
  have tv : Tendsto (v ∘ φ) atTop (𝓝 x₀) := limit_close tx te fun i => hv (φ i)
  have ts : Tendsto (s ∘ φ) atTop (𝓝 r₀) := limit_close tr te fun i => hs (φ i)
  have hleft := (tw.pow 2).mul
    (((tp.div (tp.const_sub 1) (by norm_num)).mul (curvature_limit a hr₀ tr ty)).add
      (curvature_limit a hr₀ tr tu))
  have hright := (curvature_limit a hr₀ ts tv).add_const a
  have h := le_of_tendsto_of_tendsto hright hleft
    (Eventually.of_forall fun i => (hgt (φ i)).le)
  norm_num at h
  linarith

end Normal
end Triadic
