import Triadic.ResponseConstant

/-! # Uniform estimates over all early rounds -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


/-- If estimates hold on every selected sequence of rounds at every free
ultrafilter, one constant works eventually for all eligible rounds. -/
theorem uniform_over (s : Tower) (P : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℝ) (k : ℕ)
    (hb : ∀ i j, P i j → j < s.T i)
    (h : ∀ (l : Cut s) (j : ℕ → ℕ), (∀ᶠ i in l.L, P i (j i)) →
      l.H (-(2*(k:ℤ))) (fun i => f i (j i))) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, ∀ j, P i j → |f i j| ≤ R/(s.t i)^k := by
  by_contra hbad
  have hex (n : ℕ) : ∃ i ≥ n, ∃ j, P i j ∧ (n:ℝ)+1 < |f i j| * s.t i^k := by
    by_contra! hn
    refine hbad ⟨(n:ℝ)+1,by positivity,eventually_atTop.mpr ⟨n,?_⟩⟩
    intro i hi j hj
    exact (le_div_iff₀ (pow_pos (s.positive i) k)).mpr (hn i hi j hj)
  choose m hm hj using hex
  let l₀ : Cut s := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩
  have hl : Tendsto m l₀.L atTop :=
    (tendsto_atTop_mono (f := id) hm tendsto_id).mono_left l₀.lim
  let l : Cut s := ⟨Ultrafilter.map m l₀.ul,by rw [Ultrafilter.coe_map];exact hl⟩
  have eq : l.L = Filter.map m l₀.L := Ultrafilter.coe_map _ _
  have he : ∀ᶠ i in l.L, ∃ j, P i j := by
    rw [eq,eventually_map]
    exact Eventually.of_forall fun n => (hj n).imp fun _ h => h.1
  have hx : ∀ᶠ i in l.L, ∃ j, P i j ∧ ∀ q, P i q → |f i q| ≤ |f i j| := by
    filter_upwards [he] with i hi
    let S := (range (s.T i)).filter (P i)
    have hm (q : ℕ) (hq : P i q) : q ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (hb i q hq),hq⟩
    obtain ⟨j,hj,hj'⟩ := S.exists_max_image (fun q => |f i q|) (hi.imp hm)
    exact ⟨j,(mem_filter.mp hj).2,fun q hq => hj' _ (hm _ hq)⟩
  obtain ⟨j,hj'⟩ := l.pick hx
  have ht : l.H (2*(k:ℤ)) (fun i => s.t i^k) := by
    simpa only [zpow_natCast] using (Rate.zpow_t (l := l) (b := false) (k:ℤ))
  have hu := (h l j (hj'.mono fun _ hi => hi.1)).mul ht
  rw [neg_add_cancel] at hu
  obtain ⟨R,_,hr⟩ := hu.bound
  have ha : ∀ᶠ i in l.L, ∃ j, P i j ∧ R < |f i j| * s.t i^k := by
    rw [eq,eventually_map]
    filter_upwards [l₀.ev ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop R))] with n hn
    obtain ⟨z,hz,hh⟩ := hj n
    exact ⟨z,hz,lt_trans (by linarith) hh⟩
  obtain ⟨i,hi,hi',q,hq,hq'⟩ := (hr.and (hj'.and ha)).exists
  rw [abs_mul,abs_of_pos (pow_pos (s.positive i) k),zpow_zero,mul_one] at hi
  exact not_le_of_gt hq' ((mul_le_mul_of_nonneg_right (hi'.2 _ hq)
    (pow_nonneg (s.positive i).le k)).trans hi)

end Cut

theorem expansion_proved : expansion correction := by
  intro s hμ
  refine ⟨Cut.eventually_of_all (s := s) Cut.safe_steps,?_,?_⟩
  · refine Cut.uniform_over s s.early s.drift 2 (fun _ _ h => h.1) ?_
    intro l j hj
    have hh : l.Regular (fun i => j i+1) :=
      (l.every.and hj).mono fun _ hi => (hi.1 _ hi.2).2.1
    exact Cut.hard_drift hh Cut.Below.refl
  intro A _
  obtain ⟨L,_,hl⟩ := Cut.uniform_over s
    (fun i j => s.early i j ∧ |s.x i j - two.root| ≤ A / s.t i) s.residual 3
    (fun _ _ h => h.1.1) (by
      intro l j hj
      have hh : l.Regular (fun i => j i+1) :=
        (l.every.and hj).mono fun _ hi => (hi.1 _ hi.2.1).2.1
      exact Cut.hard_residual hμ hh Cut.Below.refl (hj.mono fun _ hi => hi.2))
  exact ⟨L,hl.mono fun _ hi j hj ha => hi j ⟨hj,ha⟩⟩

end Triadic.Fine
