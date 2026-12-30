import Triadic.Amplify
import Triadic.Future

/-! The last high-codegree layers and the fresh seed layer. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n p t h : ℝ} {S T : Cert V}
  {B : Finset V} {x y : V}

theorem all_ordered (A : Palette) (G : V → V → Cert V → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : (Fintype.card V:ℝ) ≤ n) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x y, avg (coords V A) p (fun T => flag (¬G x y T)) ≤ δ) :
    avg (coords V A) p (fun T => flag (¬ ∀ x y, G x y T)) ≤ n^2*δ := by
  let J : Finset (V × V) := univ
  let Q := fun (a : V × V) T => ¬G a.1 a.2 T
  refine le_trans (avg_union_bound hp hp' J _ Q ?_) ?_
  · intro T ht
    push_neg at ht
    obtain ⟨x,y,hxy⟩ := ht
    exact ⟨(x,y),mem_univ _,hxy⟩
  · calc
      _ ≤ ∑ _ ∈ J, δ := sum_le_sum fun a _ => h a.1 a.2
      _ = (Fintype.card V:ℝ)^2*δ := by simp [J,Fintype.card_prod,sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) hd

def High (A : Palette) (t : ℝ) (S T : Cert V) := ∀ x y : V,
  x ≠ y → t ≤ ((common A S {x,y}).card:ℝ) → Obtained A ↑(S ∪ T) {x,y}

def highRate (A : Palette) (h : ℝ) := (h/16)^2 / A.k.factorial * h

theorem highRate_pos (A : Palette) (hh : 0 < h) : 0 < highRate A h := by
  unfold highRate
  positivity

theorem high_bound (S : Cert V) (hk : 2 ≤ A.k)
    (hh : 0 < h) (hn : 0 < n) (hn' : (Fintype.card V:ℝ) ≤ n)
    (hk' : (A.k:ℝ) ≤ h/16*√n) (hp : h/√n ≤ 1) :
    avg (coords V A) (h/√n) (fun T => flag (¬ High A (h/8*√n) S T)) ≤
      n^2 * exp (-(highRate A h*√n)) := by
  unfold High
  refine all_ordered A _ (by positivity) hp hn' (exp_pos _).le ?_
  intro x y
  by_cases hx : x ≠ y ∧ h/8*√n ≤ ((common A S {x,y}).card:ℝ)
  · have he := card_pair hx.1
    have hsub := offers_sub S he (A := A) le_rfl A.top
    let J := offers A S A.k {x,y}
    have hJ : highRate A h*√n ≤ (J.card:ℝ)*(h/√n) := by
      have hc := offers_lower S {x,y} hk (u := h/16*√n)
        (le_trans (by exact_mod_cast A.hk) hk') (by linarith [hx.2])
      have hl : (h/16*√n)^2/A.k.factorial ≤ (J.card:ℝ) := by
        rw [div_le_iff₀ (by positivity),mul_comm (J.card:ℝ)]
        exact hc
      calc
        _ = (h/16*√n)^2/A.k.factorial * (h/√n) := by
          unfold highRate
          field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    calc
      _ ≤ avg (coords V A) (h/√n) (fun T => flag (¬ touches J T)) := by
        refine avg_mono (by positivity) hp fun T => ?_
        by_cases hit : touches J T
        · have go := offer_get he (A := A) le_rfl A.top hit
          rw [flag_false (not_not.mpr (fun _ _ => go))]
          exact flag_nn _
        · exact (flag_le _).trans (flag_true hit).ge
      _ = (1-h/√n)^J.card := by rw [avg_not_flag,touch_prob _ _ _ hsub];ring
      _ ≤ _ := (exp_no J hp).trans (exp_le_exp.mpr (neg_le_neg hJ))
  · have g : ∀ T : Cert V, x ≠ y → h/8*√n ≤ ((common A S {x,y}).card:ℝ) →
        Obtained A ↑(S ∪ T) {x,y} := fun _ h₁ h₂ => (hx ⟨h₁,h₂⟩).elim
    simp only [flag_false (not_not.mpr (g _)),avg_const]
    exact (exp_pos _).le

def Clique (A : Palette) (S : Cert V) (B : Finset V) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Obtained A ↑S {x,y}

def Rich (A : Palette) (t : ℝ) (B : Finset V) (S : Cert V) :=
  ∀ x y, y ∈ B → x ≠ y → t ≤ ((common A S {x,y}).card:ℝ)

theorem seed_bound (hcl : Clique A S B) (hn : 16 ≤ n) (hb : 3*n/4 ≤ (B.card:ℝ))
    (hn' : (Fintype.card V:ℝ) ≤ n) (hh : 0 < h) (hp : h/√n ≤ 1) :
    avg (coords V A) (h/√n) (fun T => flag (¬ Rich A (h/8*√n) B (S ∪ T))) ≤
      n^2 * exp (-(h/8*√n)) := by
  have hn0 : 0 < n := by linarith
  have hp' : 0 ≤ h/√n := by positivity
  unfold Rich
  refine all_ordered A _ hp' hp hn' (exp_pos _).le ?_
  intro x y
  by_cases hg : y ∈ B ∧ x ≠ y
  · let Z := B \ ({x,y} : Edge V)
    have hd : Disjoint ({x,y} : Edge V) Z := disjoint_sdiff_self_right
    have hz : n/2 ≤ (Z.card:ℝ) := by
      have h : (B.card:ℝ) ≤ (Z.card:ℝ) + (({x,y} : Edge V).card:ℝ) := by
        exact_mod_cast card_le_card_sdiff_add_card
      rw [card_pair hg.2] at h
      push_cast at h
      linarith
    have hx : x ∈ ({x,y} : Edge V) := by simp
    have hc : ∀ z ∈ Z, ({x,z} : Edge V).card = 2 :=
      fun z hz => card_pair (fun eq => (disjoint_left.mp hd hx) (eq.symm ▸ hz))
    have seed : 0 < A.colours 0 := by rw [A.seed]; decide
    let D := fun z => offers A S 0 {x,z}
    refine low_tail Z D (fun z T => touches (D z) T) _ hp' hp hp'
      (fun _ _ => touches_dep _) ?_ ?_ ?_ ?_
    · intro z _ w hw hne
      exact offers_disjoint _ _ _ fun eq => hne (links_disjoint_pair hd hx hw eq).2
    · intro z hz
      unfold D
      rw [touch_prob _ _ _ (offers_sub S (hc z hz) (Nat.zero_le _) seed),offers_card]
      simp
    · intro T ht
      rw [sum_flag_card]
      have hu := lt_of_not_ge fun b => ht (fun _ _ => b)
      apply le_trans _ hu.le
      apply Nat.cast_le.mpr
      apply card_le_card
      intro z hz
      obtain ⟨hz,hhit⟩ := mem_filter.mp hz
      have hyz : y ≠ z := fun eq => (disjoint_right.mp hd hz) (by simp [eq])
      exact common_pair.mpr ⟨disjoint_right.mp hd hz,
        offer_get (hc z hz) (Nat.zero_le _) seed hhit,
        (hcl y hg.1 z (mem_sdiff.mp hz).1 hyz).mono (coe_subset.mpr subset_union_left)⟩
    · calc
        _ = n/2 * (h/√n) := by
          field_simp
          linear_combination 8*h*sq_sqrt hn0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hz hp'
  · have g : ∀ T : Cert V, y ∈ B → x ≠ y → h/8*√n ≤ ((common A (S ∪ T) {x,y}).card:ℝ) :=
      fun _ h₁ h₂ => (hg ⟨h₁,h₂⟩).elim
    simp only [flag_false (not_not.mpr (g _)),avg_const]
    exact (exp_pos _).le

end Triadic
