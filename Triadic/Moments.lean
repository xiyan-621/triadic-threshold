import Triadic.Overlap
import Triadic.Average

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {K n : ℕ} {E : Edge V} {F : Finset (Cert V)}

def X (F : Finset (Cert V)) (S : Cert V) := ∑ R ∈ F, hit R S
def Y (E : Edge V) (F : Finset (Cert V)) (S : Cert V) :=
  ∑ R ∈ F, ∑ T ∈ neighbours E F R, hit R S * hit T S

theorem Y_nn (E : Edge V) (F : Finset (Cert V)) (S : Cert V) : 0 ≤ Y E F S :=
  sum_nonneg fun R _ => sum_nonneg fun T _ => mul_nonneg (hit_nn R S) (hit_nn T S)

def common [Fintype V] (A : Palette) (S : Cert V) (E : Edge V) : Finset V :=
  (univ \ E).filter fun x => ∀ f ∈ arms E x, Obtained A (↑S) f

theorem distinct_centres [Fintype V] (P : Pool A E F K) (S : Cert V) :
    X F S ≤ ((common A S E).card : ℝ) + Y E F S := by
  let good := F.filter fun R => R ⊆ S ∧ ∀ T ∈ neighbours E F R, ¬ T ⊆ S
  have ix : ∀ R ∈ good, ∃ x, Wedge A E x R :=
    fun _ h => (P _ (mem_filter.mp h).1).2
  by_cases hV : Nonempty V
  · letI := Classical.inhabited_of_nonempty hV
    choose! f hf using ix
    have hj : good.card ≤ (common A S E).card := by
      apply card_le_card_of_injOn f
      · intro R hr
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(hf R hr).fresh⟩,
          (hf R hr).reaches (coe_subset.mpr (mem_filter.mp hr).2.1)⟩
      · intro R hR T hT eq
        by_contra ne
        have h := hf T hT
        rw [← eq] at h
        exact (mem_filter.mp hR).2.2 T (mem_filter.mpr ⟨(mem_filter.mp hT).1,
          Ne.symm ne,.inr ⟨_,(hf R hR).fresh,(hf R hR).forest.covers,h.forest.covers⟩⟩)
          (mem_filter.mp hT).2.1
    apply le_trans _ (add_le_add_right (by exact_mod_cast hj :
      (good.card : ℝ) ≤ (common A S E).card) (Y E F S))
    have hcnt : (good.card:ℝ) = ∑ R ∈ F, flag (R ∈ good) := by
      have hsub : good ⊆ F := filter_subset _ _
      calc
        _ = ∑ _ ∈ F.filter (· ∈ good), (1:ℝ) := by
          rw [filter_mem_eq_inter,inter_eq_right.mpr hsub,sum_const,nsmul_eq_mul,mul_one]
        _ = _ := by rw [sum_filter];exact sum_congr rfl (fun R _ => by by_cases H : R ∈ good <;> simp [H,flag])
    rw [hcnt,Y,← sum_add_distrib]
    apply sum_le_sum
    intro R hR
    have hn : 0 ≤ ∑ T ∈ neighbours E F R, hit R S * hit T S :=
      sum_nonneg fun T _ => mul_nonneg (hit_nn R S) (hit_nn T S)
    by_cases hs : R ⊆ S
    · by_cases hg : R ∈ good
      · rw [flag_true hg]; exact (hit_le R S).trans (le_add_of_nonneg_right hn)
      · obtain ⟨T,ht,hts⟩ : ∃ T ∈ neighbours E F R, T ⊆ S := by
          by_contra h
          exact hg (mem_filter.mpr ⟨hR,hs,fun T hT hh => h ⟨T,hT,hh⟩⟩)
        rw [flag_false hg,zero_add]
        apply le_trans _ (single_le_sum (f := fun U => hit R S * hit U S)
          (fun U _ => mul_nonneg (hit_nn R S) (hit_nn U S)) ht)
        simp [hit,hts]
    · exact (show hit R S = 0 from flag_false hs).le.trans (add_nonneg (flag_nn _) hn)
  · have hem : F = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro R hR
      obtain ⟨x,_⟩ := (P R hR).2
      exact hV ⟨x⟩
    simp [hem,X,Y]

variable [Fintype V] {p : ℝ}
theorem expected_X (P : Pool A E F K) (p : ℝ) :
    avg (coords V A) p (X F) = ∑ R ∈ F, p^R.card := by
  unfold X
  rw [avg_sum]
  apply sum_congr rfl
  intro R hr
  obtain ⟨x,h⟩ := (P R hr).2
  exact avg_hit p h.inside_coords

theorem hit_pair {T R : Cert V} (p : ℝ) (ht : T ⊆ coords V A) (hr : R ⊆ coords V A) :
    avg (coords V A) p (fun S => hit R S * hit T S) = p^R.card * p^(T \ R).card := by
  refine (avg_hit_mul p ht hr).trans ?_
  congr 5; exact Subsingleton.elim _ _

theorem expected_Y (P : Pool A E F K) (hp : 0 ≤ p) {u : ℝ}
    (h : ∀ R ∈ F, (∑ T ∈ neighbours E F R, p^(T \ R).card) ≤ u) :
    avg (coords V A) p (Y E F) ≤ (∑ R ∈ F,p^R.card)*u := by
  unfold Y
  rw [avg_sum, sum_mul]
  apply sum_le_sum
  intro R hr
  obtain ⟨x,hx⟩ := (P R hr).2
  rw [avg_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h R hr) (pow_nonneg hp _))
  rw [mul_sum]
  apply sum_le_sum
  intro T ht
  obtain ⟨y,hy⟩ := (P T (mem_filter.mp ht).1).2
  exact (hit_pair p hy.inside_coords hx.inside_coords).le

theorem second_X (P : Pool A E F K) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    avg (coords V A) p (fun S => X F S ^ 2) ≤
      (∑ R ∈ F,p^R.card)^2 + (∑ R ∈ F,p^R.card) + avg (coords V A) p (Y E F) := by
  let g := fun R T : Cert V => fun S => hit R S * hit T S
  let I := coords V A
  have h1 : avg I p (fun S => X F S ^ 2) =
      ∑ R ∈ F, ∑ T ∈ F, avg I p (g R T) := by
    simp only [sq,X,sum_mul,mul_sum,g,avg_sum]
    exact sum_comm
  have h2 : avg I p (Y E F) = ∑ R ∈ F, ∑ T ∈ neighbours E F R, avg I p (g R T) :=
    by unfold Y; simp only [g,avg_sum]
  change avg I p _ ≤ _ + avg I p _
  rw [h1,h2,sq,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro R hr
  obtain ⟨x,hx⟩ := (P _ hr).2
  have diag : p^R.card = ∑ T ∈ F, (if T = R then p^R.card else 0) := by simp [hr]
  rw [mul_sum,show (∑ t ∈ F, p^R.card * p^t.card) + p^R.card =
    (∑ t ∈ F, p^R.card * p^t.card) + ∑ T ∈ F, (if T = R then p^R.card else 0)
    from congrArg (_ + ·) diag,neighbours,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro T ht
  have hn := avg_nonneg I hp hp' (f := g R T)
    (fun _ => mul_nonneg (hit_nn _ _) (hit_nn _ _))
  obtain ⟨y,hy⟩ := (P _ ht).2
  by_cases h : related E R T
  · rw [if_pos h];apply le_add_of_nonneg_left;split <;> positivity
  rw [if_neg h,add_zero]
  unfold g I
  rw [hit_pair p hy.inside_coords hx.inside_coords]
  by_cases ht : T = R
  · subst T; simp; exact mul_nonneg (pow_nonneg hp _) (pow_nonneg hp _)
  · have hd : Disjoint T R := disjoint_left.mpr fun v h₁ h₂ =>
      h ⟨ht,.inl ⟨v,mem_inter.mpr ⟨h₁,h₂⟩⟩⟩
    rw [if_neg ht,add_zero,sdiff_eq_self_of_disjoint hd]

/-- Many successful certificates imply many different centres, up to a
penalty already bounded by the overlap calculation. -/
theorem bad_probability (P : Pool A E F K) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {m ε : ℝ} {L : ℕ} (hm : (∑ R ∈ F,p^R.card) = m)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hmL : 4*(L:ℝ) ≤ m) (hmε : 8 ≤ ε*m)
    (h : ∀ R ∈ F, (∑ T ∈ neighbours E F R, p^(T \ R).card) ≤ ε/8) :
    avg (coords V A) p (fun S => flag ((common A S E).card < L)) ≤ ε := by
  let I := coords V A
  let event := fun S : Cert V => flag ((common A S E).card < L)
  have hm0 : 0 < m := by nlinarith
  have hpoint : ∀ S, m^2/2 * event S ≤ (X F S)^2 - 2*m*X F S + m^2 + 2*m*Y E F S := by
    intro S
    have h0 := Y_nn E F S
    by_cases hb : (common A S E).card < L
    · unfold event
      rw [flag_true hb]
      have hc : ((common A S E).card : ℝ) ≤ L := by exact_mod_cast hb.le
      have hx := distinct_centres P S
      have hle : X F S ≤ m/4 + Y E F S := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hle hm0.le,sq_nonneg (X F S)]
    · unfold event
      rw [flag_false hb]
      nlinarith [sq_nonneg (X F S-m)]
  have H := avg_mono (I := I) hp hp' hpoint
  simp only [avg_mul,avg_add,avg_sub,avg_const] at H
  have ex : avg I p (X F) = m := (expected_X P p).trans hm
  have ey : avg I p (Y E F) ≤ m * (ε/8) := by
    simpa only [hm] using expected_Y P hp h
  have ex2 : avg I p (fun S => X F S ^ 2) ≤ m^2 + m + avg I p (Y E F) := by
    simpa only [hm] using second_X P hp hp'
  rw [ex] at H
  have he' : avg I p (Y E F) ≤ m/8 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left ey hm0.le
  have hq := mul_le_mul_of_nonneg_left hmε hm0.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < m^2/2)
  change m^2/2 * avg I p event ≤ _
  linarith only [H,ex2,he',ht,hq,hm0]

end Triadic
