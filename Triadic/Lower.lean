import Triadic.FiniteLower

/-! Asymptotic subcritical bound for independent rules. -/
noncomputable section
open Finset Filter Topology Real
open scoped Classical
namespace Triadic

theorem sqrt_to_top : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b^2)).mono fun _ h =>
    Real.le_sqrt_of_sq_le h

theorem log_cutoff {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ D > (0:ℝ), ∀ n : ℕ, 1 ≤ log n → ∃ L : ℕ,
      (L:ℝ) ≤ D * log n ∧ (n:ℝ)^2 * q^L ≤ 1 := by
  have ht := Real.log_neg hq hq'
  let a := 2 / (-log q)
  have ha : 0 < a := div_pos (by norm_num) (neg_pos.mpr ht)
  refine ⟨a+1,by positivity,?_⟩
  intro n hn
  have hn₀ : (0:ℝ) < n := by
    cases n with
    | zero => norm_num at hn
    | succ => positivity
  let L := ⌈a * log n⌉₊
  have hu : (L:ℝ) < a * log n + 1 := Nat.ceil_lt_add_one (mul_nonneg ha.le (by linarith))
  refine ⟨L, by linarith,?_⟩
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (a * log n)) (neg_nonneg.mpr ht.le)
  have hh' : a * log n * -log q = 2 * log n := by
    unfold a
    rw [mul_right_comm,div_mul_cancel₀ _ (neg_ne_zero.mpr ht.ne)]
  rw [hh'] at hh
  rw [← Real.log_le_log_iff (by positivity) one_pos, Real.log_one,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [hh]

variable {A : Palette} {b c z : ℝ}

/-- Exponentially small old-page price with exponent of order sqrt(log n). -/
theorem cover_old {n s : ℕ} {R B : ℝ} (hn : 0 < n)
    (hlog : 4 * log z ≤ log n) (hz : 0 < z)
    (hs : (s:ℝ) ≤ R * log n) (hB : 0 < B) (hbnd : 2 * A.k * R ≤ B^2)
    (H d : ℕ) (hd : d ≤ 2*H^2) (hd' : d ≤ A.k*s) :
    (z/√(n:ℝ))^H ≤ exp (-(√(log n)/(4*B)))^d := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 ≤ log n := Real.log_nonneg hn1
  have h₁ : (d:ℝ) ≤ 2 * (H:ℝ)^2 := by exact_mod_cast hd
  have h₂ : (d:ℝ) ≤ A.k * (s:ℝ) := by exact_mod_cast hd'
  have h₃ : (d:ℝ)^2 ≤ ((H:ℝ)*B*√(log n))^2 := by
    calc
      _ ≤ (2*(H:ℝ)^2) * (A.k * (R * log n)) := by
        rw [sq]
        exact mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
          (by positivity) (by positivity)
      _ = ((H:ℝ)^2 * log n) * (2 * A.k * R) := by ring
      _ ≤ ((H:ℝ)^2 * log n) * B^2 := mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hn']; ring
  have h₄ : (d:ℝ) ≤ H * B * √(log n) := le_of_sq_le_sq h₃ (by positivity)
  have h₅ : (d:ℝ) * (√(log n)/(4*B)) ≤ H * log n / 4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 4*B)]
    have h := mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg (log n))
    rw [mul_assoc, ← sq, Real.sq_sqrt hn'] at h
    linarith only [h]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow,Real.log_pow, Real.log_div hz.ne' (by positivity),
      Real.log_sqrt (by positivity),Real.log_exp]
  linarith only [h₅,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H)]

theorem limits_eventually (hc : 0 < c) (hb : c < b) (hb' : b < A.profile.critical) :
    ∃ z > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, ∃ τ : ℝ,
      (∀ s ≤ 1+2*A.k*L, Limits A n s b z τ) ∧ (n:ℝ)^2*(c/b)^L ≤ 1 := by
  have hbp := hc.trans hb
  have hr := A.profile.root_pos
  have hF := A.profile.F_pos hr.le
  have hh := (lt_div_iff₀ hF).mp hb'
  let z := (b * A.profile.F A.profile.root + A.profile.root) / 2
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < A.profile.root := by unfold z; linarith
  have hgap : b * A.profile.F A.profile.root ≤ z := by unfold z; linarith
  obtain ⟨D,hD,hd⟩ := log_cutoff (show 0 < c/b by positivity) ((div_lt_one hbp).mpr hb)
  let R := 1+2*(A.k:ℝ)*D
  have hR : 0 < R := by unfold R; positivity
  let B := √(2*A.k*R)+1
  have hB : 0 < B := by unfold B; positivity
  have hbnd : 2*A.k*R ≤ B^2 := by
    unfold B
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ)*A.k*R by positivity), Real.sqrt_nonneg (2*A.k*R)]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let X := fun n : ℕ => √(log n)/(4*B)
  have hX : Tendsto X atTop atTop := (sqrt_to_top.comp hlog).atTop_div_const (by positivity)
  have hlim : Tendsto (fun n : ℕ => 2 * R * (4*B)^2 * (X n ^ 2 * exp (-(X n))))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hX).const_mul (2 * R * (4*B)^2)
  refine ⟨z,hz,?_⟩
  have hdel : 0 < A.profile.root^2 - z^2 := by nlinarith
  filter_upwards [eventually_gt_atTop (0:ℕ),hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log z)),(tendsto_order.mp hlim).2 _ hdel]
      with n hn hn1 hn2 hsmall
  change 1 ≤ log n at hn1
  obtain ⟨L,hL,hcut⟩ := hd n hn1
  refine ⟨L,exp (-(X n)),?_,hcut⟩
  intro s hs
  have hs' : (s:ℝ) ≤ R * log n := by
    have h : (s:ℝ) ≤ 1+2*A.k*(L:ℝ) := by exact_mod_cast hs
    unfold R
    linarith only [h,hn1,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) A.k)]
  refine ⟨hn,hbp,hz,exp_pos _,hgap,?_,fun H d hd hd' _ => cover_old (A := A) hn hn2 hz hs' hB hbnd H d hd hd'⟩
  have he : (4*B)^2 * X n ^ 2 = log n := by
    unfold X
    rw [div_pow,Real.sq_sqrt (by linarith : 0 ≤ log n)]
    field_simp
  have hh' : 2 * (s:ℝ) * exp (-(X n)) ≤ 2*R*(4*B)^2*(X n ^ 2 * exp (-(X n))) := by
    rw [mul_assoc (2*R),← mul_assoc ((4*B)^2),he]
    nlinarith only [mul_le_mul_of_nonneg_right hs' (exp_pos (-(X n))).le]
  linarith only [hsmall,hh']

/-- A uniform version: V can be any finite ordinary vertex set of size
between 2 and n. The law can have extraneous coordinates. -/
theorem lower_uniform (A : Palette) (hc : 0 < c) (hc' : c < A.profile.critical)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V Ω : Type} [Fintype V] (e₀ : Edge V), e₀.card = 2 →
      Fintype.card V ≤ n → ∀ (S : Finset Ω) (w : Ω → ℝ) (live : Ω → Set (Trial V)),
      (∀ i, 0 ≤ w i) → Cylinders A (c/√(n:ℝ)) w live →
      (∀ i ∈ S, Propagates A (live i)) → (∑ i ∈ S, w i) < ε := by
  obtain ⟨b,hcb,hb⟩ := exists_between hc'
  obtain ⟨z,hz,hlim⟩ := limits_eventually hc hcb hb
  have tend : Tendsto (fun n : ℕ => 2 * (z/√(n:ℝ)) * (1/(1-c/b))) atTop (𝓝 0) := by
    have g := (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop z
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      ((g.const_mul 2).mul_const (1/(1-c/b)))
  filter_upwards [hlim,(tendsto_order.mp tend).2 _ hε] with n law bound
  obtain ⟨L,τ,hl,hcut⟩ := law
  intro V Ω inst e₀ he hv S w live hw cyl hp
  exact lt_of_le_of_lt (finite_lower S e₀ he hc.le hcb hl hcut hw cyl hv hp) bound

end Triadic
