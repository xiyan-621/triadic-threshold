import Triadic.HeatStep

/-! # Calibrating the test more cheaply than an excess probability -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

/-- r starts at V + 2d. At the desired observation it is near 2d.
The offset b is the signed distance in innovation units. -/
structure Barrier (V b : ℝ) where
  a : ℝ
  d : ℝ
  ε : ℝ
  a_pos : 0 < a
  d_pos : 0 < d
  eps_pos : 0 < ε
  accurate : Accurate a d (V+2*d) (√(1/a)) ε
  terminal : ∀ r x : ℝ, d ≤ r → r ≤ 3*d → a/2 ≤ x → 1 ≤ price a r x

variable {V b : ℝ}

def Barrier.cost (w : Barrier V b) := price w.a (V+2*w.d) (b+w.a)

theorem cost_limit (a b V : ℝ) (hv : 0 < V) :
    ContinuousAt (fun z => price a (V+2*z) b) 0 := by
  have hr : ContinuousAt (fun z => √(V+2*z)) 0 := by fun_prop
  have hn : √(V+2*0) ≠ 0 := by rw [mul_zero,add_zero]; exact (sqrt_pos.mpr hv).ne'
  unfold price
  exact (cdf_cont.continuousAt.comp (continuousAt_const.div hr hn)).add (by fun_prop)

theorem choose_barrier (hv : 0 < V) {q : ℝ} (hq : cdf (b/√V) < q) :
    ∃ w : Barrier V b, w.cost < q := by
  have hfirst : ContinuousAt (fun a => price a V (b+a)) 0 := by
    unfold price
    exact (cdf_cont.continuousAt.comp (by fun_prop)).add (by fun_prop)
  have h₀ : price 0 V (b+0) < q := by simpa [price] using hq
  obtain ⟨a,ha,h₁⟩ := ((eventually_mem_nhdsWithin (α := ℝ) (s := Ioi 0) (a := 0)).and
    ((hfirst.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < a at ha
  change price a V (b+a) < q at h₁
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_order.mp cdf_top).1 (1-a) (by linarith))).exists
  have h₂ : price a (V+2*0) (b+a) < q := by simpa using h₁
  have h₃ : ContinuousAt (fun z' => z*√(3*z')) (0:ℝ) := by fun_prop
  have h₄ : z*√(3*0) < a/2 := by simp [ha]
  obtain ⟨d,hd,h₅,h₆⟩ := ((eventually_mem_nhdsWithin (α := ℝ) (s := Ioi 0) (a := 0)).and
    ((((cost_limit a (b+a) V hv).eventually (gt_mem_nhds h₂)).and
      (h₃.eventually (gt_mem_nhds h₄))).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < d at hd
  change z * √(3*d) < a/2 at h₆
  obtain ⟨ε,hε,he⟩ := accurate ha hd (V+2*d) (√(1/a))
  refine ⟨⟨a,d,ε,ha,hd,hε,he,?_⟩,h₅⟩
  intro r x hr hr' hx
  have hr₀ := hd.trans_le hr
  have hzx : z ≤ x / √r := by
    rw [le_div_iff₀ (sqrt_pos.mpr hr₀)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hr') hz.le).trans (h₆.le.trans hx)
  have hu := hz'.trans_le (cdf_strict.monotone hzx)
  unfold price
  linarith only [hu,mul_nonneg ha.le (sq_nonneg x),mul_nonneg ha.le hr₀.le]

end Normal
end Triadic
