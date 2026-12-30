import Triadic.Adaptive
import Triadic.GapLimit

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {M n : ℕ} {p q D : ℝ}

/-- The loss of affinity of the two output laws is bounded by a success budget. -/
theorem log_affinity_bound (V : Type) [Fintype V] (A : Palette) (M : ℕ)
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    -8*p^2*(1-q)*log (affinity (truncated V A M p) (truncated V A M q)) ≤
      M*(q-p)^2 := by
  let E := (q-p)^2 / (8*p^2*(1-q))
  have hr : 0 < 8*p^2*(1-q) := by have := sub_pos.mpr hq;positivity
  have he : 0 ≤ E := div_nonneg (sq_nonneg _) hr.le
  have hc : 8*p^2*(1-q)*E = (q-p)^2 := by unfold E;field_simp
  have hh := log_le_log (exp_pos _) (truncated_affinity V A M hp hpq hq he hc.ge)
  rw [log_exp] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,congrArg (fun z => (M:ℝ)*z) hc]

def cutRate (A : Palette) (D : ℝ) (n : ℕ) (p : ℝ) :=
  let V := Fin (n-A.k)
  truncated V A (earlyStop V D √n) p

def cost (A : Palette) (D : ℝ) (n : ℕ) (p q : ℝ) :=
  -8*(√n*p)^2*(1-q)*log (affinity (cutRate A D n p) (cutRate A D n q))

theorem scaled_cost (A : Palette) (hd : 0 < D) (hs : 1 ≤ √(n:ℝ))
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    cost A D n p q ≤ (4*D+1)*((n:ℝ)*√(√n)*(q-p))^2 := by
  let V := Fin (n-A.k)
  let M := earlyStop V D √n
  calc
    _ ≤ (√n)^2 * (M*(q-p)^2) := by
      have h := log_affinity_bound V A M hp hpq hq
      unfold cost cutRate
      dsimp only [M,V] at *
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (√(n:ℝ)))]
    _ ≤ (√n)^2 * ((4*D+1)*(√n)^3*(q-p)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (earlyStop_le V hd hs)
        (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow ((n:ℝ)*_),mul_pow (n:ℝ),sq_sqrt (sqrt_nonneg _),
        show (√(n:ℝ))^3 = (n:ℝ)*√n by rw [pow_succ,sq_sqrt (by positivity)],
        sq_sqrt (by positivity)]
      ring

theorem tendsto_affinity {f g : ℕ → ℝ} {u v : ℝ} (hf : Tendsto f atTop (𝓝 u))
    (hg : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n => affinity (f n) (g n)) atTop (𝓝 (affinity u v)) := by
  unfold affinity
  exact (hf.sqrt.mul hg.sqrt).add
    (((tendsto_const_nhds.sub hf).sqrt).mul (tendsto_const_nhds.sub hg).sqrt)

theorem affinity_interior {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    0 < affinity u v ∧ affinity u v < 1 := by
  have hv' := hu.trans huv
  have h := affinity_lower ⟨hu.le,(huv.trans hv).le⟩ ⟨hv'.le,hv.le⟩
  exact ⟨by unfold affinity;positivity,by linarith only [h,sq_pos_of_pos (sub_pos.mpr huv)]⟩

theorem cost_limit {u v c : ℝ} {f g : ℕ → ℝ} (hf : Tendsto (fun n : ℕ => √n*f n) atTop (𝓝 c))
    (hg : Tendsto g atTop (𝓝 0)) (h : 0 < affinity u v)
    (hu : Tendsto (fun n => cutRate A D n (f n)) atTop (𝓝 u))
    (hv : Tendsto (fun n => cutRate A D n (g n)) atTop (𝓝 v)) :
    Tendsto (fun n => cost A D n (f n) (g n)) atTop (𝓝 (-8*c^2*log (affinity u v))) := by
  have ha := (tendsto_affinity hu hv).log h.ne'
  have hx := ((tendsto_const_nhds (x := (-8:ℝ))).mul (hf.pow 2)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub hg)
  simpa only [cost,sub_zero,mul_one] using hx.mul ha

end Triadic
