import Triadic.Closure

/-! Hellinger affinity between two Bernoulli laws and its behavior under binary branching. -/
noncomputable section
open Real
namespace Triadic
variable {x y a b c d x₀ x₁ y₀ y₁ p q : ℝ}

def affinity (x y : ℝ) := √x * √y + √(1-x) * √(1-y)

theorem affinity_self (hx : x ∈ Set.Icc (0:ℝ) 1) : affinity x x = 1 := by
  rw [affinity,← sq,← sq,sq_sqrt hx.1,sq_sqrt (sub_nonneg.mpr hx.2)]
  ring

theorem affinity_defect (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    2*(1-affinity x y) = (√y-√x)^2 + (√(1-x)-√(1-y))^2 := by
  unfold affinity
  linarith only [sq_sqrt hx.1,sq_sqrt hy.1,sq_sqrt (sub_nonneg.mpr hx.2),
    sq_sqrt (sub_nonneg.mpr hy.2)]

theorem affinity_le (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    affinity x y ≤ 1 := by
  linarith only [affinity_defect hx hy,sq_nonneg (√y-√x),sq_nonneg (√(1-x)-√(1-y))]

theorem affinity_lower (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (y-x)^2 ≤ 8*(1-affinity x y) := by
  have h₁ : √x ≤ 1 := sqrt_le_iff.mpr ⟨one_pos.le,by rw [one_pow];exact hx.2⟩
  have h₂ : √y ≤ 1 := sqrt_le_iff.mpr ⟨one_pos.le,by rw [one_pow];exact hy.2⟩
  have eq : (y-x)^2 = (√y+√x)^2*(√y-√x)^2 := by
    rw [← mul_pow,← sq_sub_sq,sq_sqrt hx.1,sq_sqrt hy.1]
  have hm : (√y+√x)^2 ≤ 4 := by
    nlinarith [sqrt_nonneg x,sqrt_nonneg y]
  linarith only [eq,mul_le_mul_of_nonneg_right hm (sq_nonneg (√y-√x)),
    affinity_defect hx hy,sq_nonneg (√(1-x)-√(1-y))]

theorem sq_root_gap (hx : 0 ≤ x) (hxy : x ≤ y) :
    4*x*(√y-√x)^2 ≤ (y-x)^2 := by
  have hy := hx.trans hxy
  have hm : 4*x ≤ (√y+√x)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt hxy) (sqrt_nonneg x),sq_sqrt hx]
  apply le_trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [← mul_pow,← sq_sub_sq,sq_sqrt hx,sq_sqrt hy]

theorem affinity_upper (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    8*p*(1-q)*(1-affinity p q) ≤ (q-p)^2 := by
  have h := sq_root_gap hp hpq
  have h' := sq_root_gap (sub_nonneg.mpr hq) (show 1-q ≤ 1-p by linarith)
  rw [show 1-p-(1-q) = q-p by ring] at h'
  have he := affinity_defect ⟨hp,hpq.trans hq⟩ ⟨hp.trans hpq,hq⟩
  linarith only [congrArg (fun z => 4*p*(1-q)*z) he,
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left h' hp, mul_le_mul_of_nonneg_right hpq (sq_nonneg (q-p))]

theorem cs_root (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√b + √c*√d ≤ √(a+c)*√(b+d) := by
  rw [← sqrt_mul (add_nonneg ha hc)]
  apply (le_sqrt (by positivity) (by positivity)).mpr
  calc
    _ ≤ (√a*√b + √c*√d)^2 + (√a*√d - √c*√b)^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ((√a)^2 + (√c)^2)*((√b)^2+(√d)^2) := by ring
    _ = _ := by rw [sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]

theorem affinity_step (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h₀ : x₀ ∈ Set.Icc (0:ℝ) 1) (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1)
    (g₀ : y₀ ∈ Set.Icc (0:ℝ) 1) (g₁ : y₁ ∈ Set.Icc (0:ℝ) 1) :
    √(1-p)*√(1-q)*affinity x₀ y₀ + √p*√q*affinity x₁ y₁ ≤
      affinity ((1-p)*x₀+p*x₁) ((1-q)*y₀+q*y₁) := by
  have hp' := sub_nonneg.mpr hp.2
  have hq' := sub_nonneg.mpr hq.2
  have h := cs_root (mul_nonneg hp' h₀.1) (mul_nonneg hq' g₀.1)
    (mul_nonneg hp.1 h₁.1) (mul_nonneg hq.1 g₁.1)
  have g := cs_root (mul_nonneg hp' (sub_nonneg.mpr h₀.2))
    (mul_nonneg hq' (sub_nonneg.mpr g₀.2))
    (mul_nonneg hp.1 (sub_nonneg.mpr h₁.2)) (mul_nonneg hq.1 (sub_nonneg.mpr g₁.2))
  simp only [sqrt_mul hp',sqrt_mul hq',sqrt_mul hp.1,sqrt_mul hq.1] at h g
  rw [show (1-p)*(1-x₀)+p*(1-x₁) = 1-((1-p)*x₀+p*x₁) by ring,
    show (1-q)*(1-y₀)+q*(1-y₁) = 1-((1-q)*y₀+q*y₁) by ring] at g
  unfold affinity
  linarith only [h,g]

end Triadic
