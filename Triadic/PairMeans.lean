import Triadic.AddLegs

/-! # Ordered pairs and centering -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] {M : Edge V → ℝ}

omit [Fintype V] in
theorem duo_cases {u v x y : V} (h : x ≠ y) :
    duo u v = duo x y ↔ u = x ∧ v = y ∨ u = y ∧ v = x := by
  constructor
  · intro he
    have h₁ : x ∈ duo u v := by rw [he];simp [duo]
    have h₂ : y ∈ duo u v := by rw [he];simp [duo]
    simp [duo] at h₁ h₂
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (h (h₁.trans h₂.symm)).elim
    · exact .inl ⟨h₁.symm,h₂.symm⟩
    · exact .inr ⟨h₂.symm,h₁.symm⟩
    exact (h (h₁.trans h₂.symm)).elim
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact duo_swap _ _

theorem count_duo (e : Edge V) (he : e ∈ allPairs V) (c : ℝ) :
    (∑ u : V, ∑ v : V, if duo u v = e then c else 0) = 2*c := by
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp (mem_allPairs.mp he)
  have hx (u v : V) : (if duo u v = duo x y then c else 0) =
      (if u = x then if v = y then c else 0 else 0) +
      (if u = y then if v = x then c else 0 else 0) := by
    simp only [duo_cases h]
    by_cases hu : u = x
    · subst u;simp [h]
    simp [hu,ite_and]
  simp_rw [show ({x,y} : Edge V) = duo x y by rfl,hx,sum_add_distrib]
  simp [two_mul]

theorem sum_duo (hd : ∀ x, M (duo x x) = 0) :
    (∑ u, ∑ v, M (duo u v)) = 2 * ∑ e ∈ allPairs V, M e := by
  have he (u v : V) : M (duo u v) =
      ∑ e ∈ allPairs V, if duo u v = e then M e else 0 := by
    by_cases h : u = v
    · subst v
      rw [hd];simp [mem_allPairs,duo]
    exact (sum_ite_eq_of_mem _ _ M (mem_allPairs.mpr (duo_size h))).symm
  calc
    _ = ∑ u : V, ∑ v : V, ∑ e ∈ allPairs V, if duo u v = e then M e else 0 :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => he _ _
    _ = _ := by
      simp_rw [sum_comm (s := univ) (t := allPairs V)]
      rw [mul_sum]
      exact sum_congr rfl fun e he => count_duo e he _

def pairMean (M : Edge V → ℝ) :=
  single univ fun x => single univ fun y => M (duo x y)

theorem full_mean (hd : ∀ x, M (duo x x) = 0) :
    pairMean M = 2*(∑ e ∈ allPairs V, M e)/(Fintype.card V:ℝ)^2 := by
  unfold pairMean single
  simp only [div_eq_mul_inv,← sum_mul,sum_duo hd]
  ring

end Triadic.Names
namespace Triadic.Fine.Tower
open Names
variable (s : Tower) {i j : ℕ}

theorem B_diag (j : ℕ) (x : s.V i) : s.B i j (duo x x) = 0 := by
  have hn : duo x x ∉ s.G i j := fun h => (by simpa [duo] using s.sound i j _ h : False)
  simp [B,A,hn]

theorem Z_diag (j : ℕ) (x : s.V i) : s.Z i j (duo x x) = 0 :=
  show s.t i ^ 2 * (s.data i).run.noise j x x = 0 by rw [RoundPath.noise_diag,mul_zero]

theorem sum_B (i j : ℕ) :
    ∑ e ∈ allPairs (s.V i), s.B i j e = s.t i^2*(s.G i j).card := by
  have hh : (allPairs (s.V i)).filter (· ∈ s.G i j) = s.G i j := by
    ext e
    exact mem_filter.trans ⟨And.right,fun h => ⟨mem_allPairs.mpr (s.sound _ _ e h),h⟩⟩
  simp only [B,A,← mul_sum,sum_flag_card,hh]

theorem mean_B (i j : ℕ) : pairMean (s.B i j) = s.x i j := by
  rw [full_mean (s.B_diag _),s.sum_B,s.card,x]
  have ht := s.positive i
  field_simp
  ring

theorem mean_X (i j : ℕ) : pairMean (s.X i j) = 0 := by
  have hc : (0:ℝ) < Fintype.card (s.V i) := by exact_mod_cast Fintype.card_pos
  have he (a : ℝ) : single (univ : Finset (s.V i)) (fun _ => a) = a := by
    simp only [single,sum_const,nsmul_eq_mul,card_univ]
    field_simp
  unfold pairMean X
  simp only [single_sub,he]
  exact sub_eq_zero.mpr (s.mean_B i j)

end Triadic.Fine.Tower
