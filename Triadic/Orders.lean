import Triadic.PathCut

/-!
# Estimates with and without subpower losses

The unit of degree is v = N^(1/8). The soft version allows a fixed power
of u, hence can be upgraded to a hard estimate at any larger degree.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
namespace Tower

def cost (s : Tower) (b : Bool) (i : ℕ) : ℝ := if b then s.u i else 2
theorem cost_ge (s : Tower) (b : Bool) (i : ℕ) : 2 ≤ s.cost b i := by
  cases b
  · exact le_rfl
  exact (show (2:ℝ) ≤ 100 by norm_num).trans ((s.hundred i).trans (s.log_le i))
theorem cost_one (s : Tower) (b : Bool) (i : ℕ) : 1 ≤ s.cost b i :=
  (by norm_num : (1:ℝ) ≤ 2).trans (s.cost_ge b i)
theorem cost_pos (s : Tower) (b : Bool) (i : ℕ) : 0 < s.cost b i :=
  one_pos.trans_le (s.cost_one b i)

end Tower
namespace Cut
variable {s : Tower} (l : Cut s)

def Rate (b : Bool) (d : ℤ) (f : ℕ → ℝ) :=
  ∃ m : ℕ, ∀ᶠ i in l.L, |f i| ≤ s.cost b i ^ m * s.v i ^ d
abbrev O := l.Rate true
abbrev H := l.Rate false

variable {l} {b : Bool} {d e : ℤ} {f g : ℕ → ℝ}

theorem Rate.of_le (h : l.Rate b d f) (h' : ∀ᶠ i in l.L, |g i| ≤ |f i|) :
    l.Rate b d g := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,(hm.and h').mono fun _ e => e.2.trans e.1⟩

theorem Rate.of_eq (h : l.Rate b d f) (h' : ∀ᶠ i in l.L, g i = f i) :
    l.Rate b d g := h.of_le (h'.mono fun _ he => (congrArg abs he).le)

theorem Rate.up (h : l.Rate b d f) (hd : d ≤ e) : l.Rate b e f := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,hm.mono fun i hi => hi.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (s.v_one i) hd) (pow_nonneg (s.cost_pos b i).le _))⟩

theorem Rate.soft (h : l.Rate b d f) : l.O d f := by
  cases b
  · obtain ⟨m,hm⟩ := h
    exact ⟨m,hm.mono fun i hi => hi.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (s.cost_ge true i) m)
      (zpow_nonneg (s.v_pos i).le _))⟩
  exact h

theorem Rate.save (h : l.Rate b d f) (hd : d < e) : ∀ᶠ i in l.L, |f i| ≤ s.v i ^ e := by
  obtain ⟨m,hm⟩ := h.soft
  filter_upwards [hm,l.room m] with i hi hr
  refine hi.trans ((mul_le_mul_of_nonneg_right hr (zpow_nonneg (s.v_pos i).le d)).trans ?_)
  rw [mul_comm,← zpow_add_one₀ (s.v_pos i).ne']
  exact zpow_le_zpow_right₀ (s.v_one i) (by omega)

theorem Rate.hard (h : l.Rate b d f) (hd : d < e) : l.H e f :=
  ⟨0,by simpa using h.save hd⟩

theorem Rate.bound (h : l.H d f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l.L, |f i| ≤ C * s.v i ^ d := by
  obtain ⟨m,hm⟩ := h
  exact ⟨2^m,by positivity,hm⟩

theorem Rate.trim (h : l.Rate b d f) (he : d < 0) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in l.L, |f i| ≤ a := by
  obtain ⟨m,hm⟩ := h.soft
  filter_upwards [hm,l.room (m+1),l.u_ge (1/a)] with i hi hr hu
  have hv := s.v_pos i
  have hp := s.u_pos i
  rw [pow_succ] at hr
  rw [div_le_iff₀ ha] at hu
  refine hi.trans ((mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (s.v_one i)
    (show d ≤ -1 by omega)) (pow_nonneg hp.le m)).trans ?_)
  rw [zpow_neg_one,← div_eq_mul_inv,div_le_iff₀ hv,mul_comm a]
  exact (le_mul_of_one_le_right (pow_nonneg hp.le _) hu).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr ha.le)

theorem Rate.neg (h : l.Rate b d f) : l.Rate b d (fun i => - f i) :=
  h.of_le (Eventually.of_forall fun _ => (abs_neg _).le)
theorem Rate.abs (h : l.Rate b d f) : l.Rate b d (fun i => |f i|) :=
  h.of_le (Eventually.of_forall fun _ => (abs_abs _).le)

theorem Rate.add (h : l.Rate b d f) (k : l.Rate b d g) :
    l.Rate b d (fun i => f i + g i) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  refine ⟨max m n + 1,?_⟩
  filter_upwards [hm,hn] with i hi hj
  have h₁ := s.cost_one b i
  have h₂ := s.cost_ge b i
  refine (abs_add_le _ _).trans ((add_le_add hi hj).trans ?_)
  rw [← add_mul,pow_succ]
  apply mul_le_mul_of_nonneg_right _ (zpow_nonneg (s.v_pos i).le _)
  exact (add_le_add (pow_le_pow_right₀ h₁ (le_max_left m n))
    (pow_le_pow_right₀ h₁ (le_max_right m n))).trans (by
      rw [← mul_two];exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg (s.cost_pos b i).le _))

theorem Rate.sub (h : l.Rate b d f) (k : l.Rate b d g) :
    l.Rate b d (fun i => f i - g i) := h.add k.neg

theorem Rate.mul (h : l.Rate b d f) (k : l.Rate b e g) :
    l.Rate b (d+e) (fun i => f i * g i) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := k
  refine ⟨m+n,?_⟩
  filter_upwards [hm,hn] with i hi hj
  rw [abs_mul,pow_add,zpow_add₀ (s.v_pos i).ne',mul_mul_mul_comm]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

end Cut
end Triadic.Fine
