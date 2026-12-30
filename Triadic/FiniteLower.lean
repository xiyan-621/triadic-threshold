import Triadic.Queue

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V Ω J : Type} [Fintype V] {A : Palette}

/-- The union bound for unnormalised weights. -/
theorem cover_sum (S : Finset Ω) (I : Finset J) (E : J → Finset Ω) (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i ∈ S, ∃ j ∈ I, i ∈ E j) :
    ∑ i ∈ S, w i ≤ ∑ j ∈ I, ∑ i ∈ E j, w i := by
  let U := S ∪ I.biUnion E
  have hE (j) (hj : j ∈ I) : E j ⊆ U := fun x hx =>
    mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,hj,hx⟩))
  have H (j) (hj : j ∈ I) :
      ∑ i ∈ E j, w i = ∑ i ∈ U, if i ∈ E j then w i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hE j hj)]
  rw [sum_congr rfl H,sum_comm]
  rw [← inter_eq_right.mpr (show S ⊆ U from subset_union_left),← filter_mem_eq_inter,sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · obtain ⟨j,hj,hij⟩ := h i hi
    exact le_trans (by simp [hij] : w i ≤ if i ∈ E j then w i else 0)
      (single_le_sum (f := fun k => if i ∈ E k then w i else 0)
        (fun k _ => by dsimp; split <;> simp [hw]) hj)
  · exact sum_nonneg fun _ _ => by split <;> simp [hw]

theorem geom_budget {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (∑ i ∈ range n, q^i) ≤ 1/(1-q) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-q),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 n)

namespace Program

def dummy (V : Type) (A : Palette) : Program V A where
  rule _ := (∅,0)
  time _ := 0
  valid e he := by simp [Legal,he,A.seed]
  earlier _ _ f hf := by simp [links] at hf

end Program

variable {n L : ℕ} {b z τ c : ℝ} {w : Ω → ℝ} {live : Ω → Set (Trial V)}

theorem size_window (D : Ω → Program V A) (e : Edge V) (he : e.card = 2)
    (S : Finset Ω) (a T : ℕ)
    (hc : 0 ≤ c) (hb : c < b)
    (hl : ∀ s ≤ T, Limits A n s b z τ)
    (hw : ∀ i, 0 ≤ w i) (cyl : Cylinders A (c/Real.sqrt n) w live)
    (hv : Fintype.card V ≤ n)
    (ha : ∀ i ∈ S, ∀ f, f.card = 2 → (f,(D i).rule f) ∈ live i)
    (hs : ∀ i ∈ S, a ≤ ((D i).reach e).card ∧ ((D i).reach e).card ≤ T) :
    (∑ i ∈ S, w i) ≤ (z/Real.sqrt n * (c/b)^a) * (1 / (1-c/b)) := by
  let E := fun j => S.filter fun i => ((D i).reach e).card = a+j
  have h0 := hl 0 (Nat.zero_le T)
  have hz := h0.hz
  have hbp := h0.hb
  have hq : c/b < 1 := (div_lt_one hbp).mpr hb
  have hq' : 0 ≤ c/b := by positivity
  calc
    _ ≤ ∑ j ∈ range (T+1), ∑ i ∈ E j, w i := by
      apply cover_sum S _ E w hw
      intro i hi
      obtain ⟨h1,h2⟩ := hs i hi
      refine ⟨((D i).reach e).card-a,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,?_⟩⟩
      omega
    _ ≤ ∑ j ∈ range (T+1), (z/Real.sqrt n * (c/b)^a) * (c/b)^j := by
      apply sum_le_sum
      intro j _
      rw [mul_assoc, ← pow_add]
      rcases (E j).eq_empty_or_nonempty with h|⟨i,hi⟩
      · rw [h,sum_empty];positivity
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
      have ht := (hs i h₁).2
      rw [h₂] at ht
      exact fixed_size (D := D) he (hl _ ht) hc cyl hv
        (fun _ h => (mem_filter.mp h).2) (fun _ h => ha _ (mem_filter.mp h).1)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_budget hq' hq _) (by positivity)

theorem finite_lower (S : Finset Ω) (e₀ : Edge V) (he : e₀.card = 2)
    (hc : 0 ≤ c) (hb : c < b)
    (hl : ∀ s ≤ 1+2*A.k*L, Limits A n s b z τ)
    (cut : (n:ℝ)^2 * (c/b)^L ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (cyl : Cylinders A (c/Real.sqrt n) w live)
    (hv : Fintype.card V ≤ n)
    (hp : ∀ i ∈ S, Propagates A (live i)) :
    (∑ i ∈ S, w i) ≤ 2 * (z/Real.sqrt n) * (1 / (1-c/b)) := by
  have hD (i : Ω) : ∃ d : Program V A, i ∈ S →
      ∀ e, e.card = 2 → (e,d.rule e) ∈ live i := by
    by_cases hi : i ∈ S
    · obtain ⟨d,hd⟩ := hp i hi
      exact ⟨d,fun _ => hd⟩
    · exact ⟨Program.dummy V A,by simp [hi]⟩
  choose D ha using hD
  let T := 1+2*A.k*L
  let big := fun i => ∃ e ∈ allPairs V, L ≤ ((D i).reach e).card
  let E := fun e => S.filter fun i => L ≤ ((D i).reach e).card ∧ ((D i).reach e).card ≤ T
  have l := hl 0 (by omega)
  have hz := l.hz
  have hbp := l.hb
  have hq : 0 < 1-c/b := sub_pos.mpr ((div_lt_one hbp).mpr hb)
  have sm : ∑ i ∈ S.filter (fun i => ¬ big i), w i ≤ z/Real.sqrt n * (1/(1-c/b)) := by
    have hh := size_window D e₀ he (S.filter (fun i => ¬ big i)) 0 T hc hb hl hw cyl hv
      (fun i hi => ha i (mem_filter.mp hi).1) (by
        intro i hi
        have a : ((D i).reach e₀).card < L := lt_of_not_ge
          fun hh => (mem_filter.mp hi).2 ⟨e₀,mem_allPairs.mpr he,hh⟩
        have := Nat.mul_le_mul_right L (show 1 ≤ 2*A.k by have := A.hk;omega)
        unfold T
        exact ⟨Nat.zero_le _,by omega⟩)
    simpa using hh
  have lg : ∑ i ∈ S.filter big, w i ≤ z/Real.sqrt n * (1/(1-c/b)) := by
    calc
      _ ≤ ∑ e ∈ allPairs V, ∑ i ∈ E e, w i := by
        apply cover_sum _ _ E w hw
        intro i hi
        obtain ⟨hi,hbi⟩ := mem_filter.mp hi
        obtain ⟨e,he,h⟩ := (D i).intermediate_size hbi
        exact ⟨e,he,mem_filter.mpr ⟨hi,h⟩⟩
      _ ≤ ∑ _ ∈ allPairs V, z/Real.sqrt n * (c/b)^L * (1/(1-c/b)) := by
        apply sum_le_sum
        intro e h
        exact size_window D e (mem_allPairs.mp h) (E e) L T hc hb hl hw cyl hv
          (fun i hi => ha i (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hcount : ((allPairs V).card : ℝ) ≤ (n:ℝ)^2 := by
          rw [allPairs, card_powersetCard,card_univ]
          exact_mod_cast (Nat.choose_le_pow (Fintype.card V) 2).trans (Nat.pow_le_pow_left hv 2)
        have bb := (mul_le_mul_of_nonneg_right hcount
          (show 0 ≤ (c/b)^L by positivity)).trans cut
        have hh := mul_le_mul_of_nonneg_right bb
          (show 0 ≤ z/Real.sqrt n * (1/(1-c/b)) by positivity)
        linarith only [hh]
  rw [← sum_filter_add_sum_filter_not S big]
  linarith only [sm,lg]

end Triadic
