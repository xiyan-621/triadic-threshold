import Triadic.Failures

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {p s b : ℝ} {Y Z : Finset V}

def crossCount (G : Graph V) (Y Z : Finset V) : ℝ :=
  ∑ y ∈ Y, ((row G y ∩ Z).card:ℝ)

theorem cross_sum (G : Graph V) (Y Z : Finset V) :
    crossCount G Y Z = ∑ a ∈ Y ×ˢ Z, flag (({a.1,a.2} : Edge V) ∈ G) := by
  rw [sum_product]
  apply sum_congr rfl
  intro y hy
  rw [sum_flag_card]
  have eq : row G y ∩ Z = Z.filter fun z => ({y,z} : Edge V) ∈ G := by
    ext z; simp [and_comm]
  rw [eq]

theorem cross_comm (G : Graph V) (Y Z : Finset V) : crossCount G Y Z = crossCount G Z Y := by
  rw [cross_sum,cross_sum,sum_product,sum_product,sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by simp [pair_comm]

def Expands (b s : ℝ) (G : Graph V) :=
  ∀ Y : Finset V, (Y.card:ℝ) ≤ 2*s^2/3 → b*s*Y.card ≤ crossCount G Y Yᶜ

def initial (a : V × V) : Trial V := ({a.1,a.2},∅,0)

omit [Fintype V] in
theorem dist_spines (hd : Disjoint Y Z) :
    (↑(Y ×ˢ Z) : Set (V × V)).PairwiseDisjoint (fun a => ({initial a} : Cert V)) := by
  intro a ha b hb hab
  refine disjoint_singleton_left.mpr fun h => hab ?_
  have he : ({a.1,a.2} : Edge V) = {b.1,b.2} := congrArg Prod.fst (mem_singleton.mp h)
  obtain ⟨e,f⟩ := links_disjoint_pair hd (mem_product.mp ha).1 (mem_product.mp hb).2 he
  exact Prod.ext e f

omit [Fintype V] in
theorem initial_legal (A : Palette) (hd : Disjoint Y Z) (a : V × V) (ha : a ∈ Y ×ˢ Z) :
    Legal A (initial a).1 (initial a).2 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  have he : a.1 ≠ a.2 := fun h => disjoint_left.mp hd h₁ (h.symm ▸ h₂)
  exact ⟨card_pair he, disjoint_empty_right _, by simp [initial],by simp [initial,A.seed]⟩

theorem cut_tail (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : Disjoint Y Z)
    {t : ℝ} (ht : 4*t ≤ Y.card*(Z.card:ℝ)*p) :
    avg (coords V A) p (fun T => flag (crossCount (graph A T) Y Z < t)) ≤ exp (-t) := by
  let D := fun a : V × V => ({initial a} : Cert V)
  refine low_tail (Y ×ˢ Z) D (fun a T => touches (D a) T) _ hp hp' hp
    (fun _ _ => touches_dep _) (dist_spines hd) ?_ ?_ ?_
  · intro a ha
    have hs : D a ⊆ coords V A :=
      singleton_subset_iff.mpr (mem_coords.mpr (initial_legal A hd a ha))
    rw [touch_prob _ _ _ hs]
    simp [D]
  · intro T hT
    apply le_trans _ hT.le
    rw [cross_sum]
    refine sum_le_sum fun a ha => ?_
    by_cases h : touches (D a) T
    · obtain ⟨i,hi,ht⟩ := touches_iff.mp h
      have hi' := mem_singleton.mp hi
      subst i
      have he : ({a.1,a.2} : Edge V) ∈ graph A T :=
        mem_graph.mpr ⟨1,_,initial_legal A hd a ha,ht,by simp [initial,links]⟩
      rw [flag_true he]
      exact flag_le _
    · rw [flag_false h];exact flag_nn _
  · simpa only [card_product,Nat.cast_mul] using ht

theorem cast_compl (Y : Finset V) : (Yᶜ.card:ℝ) = (Fintype.card V:ℝ) - Y.card := by
  rw [card_compl,Nat.cast_sub (card_le_univ _)]

theorem expansion_tail (V : Type) [Fintype V] (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 < s) (hb : 16*b ≤ p*s)
    (hN : 11*s^2/12 ≤ (Fintype.card V:ℝ)) (hN' : (Fintype.card V:ℝ) ≤ s^2)
    (hsmall : s^2 * exp (-(b*s)) ≤ 1) :
    avg (coords V A) p (fun T => flag (¬ Expands b s (graph A T))) ≤
      (s^2)^2*exp (-(b*s)) := by
  let N := Fintype.card V
  let P := fun (Y : Finset V) (T : Cert V) =>
    (Y.card:ℝ) ≤ 2*s^2/3 ∧ crossCount (graph A T) Y Yᶜ < b*s*Y.card
  let Q := fun (j : ℕ) (T : Cert V) => ∃ Y : Finset V, Y.card = j ∧ P Y T
  let F := coords V A
  have bound : ∀ j ∈ Icc 1 N, avg F p (fun T => flag (Q j T)) ≤ s^2*exp (-(b*s)) := by
    intro j hj
    let J := (univ : Finset V).powersetCard j
    refine le_trans (avg_union_bound hp hp' J (Q j) P ?_) ?_
    · rintro T ⟨Y,hy,h⟩
      exact ⟨Y,mem_powersetCard.mpr ⟨subset_univ _,hy⟩,h⟩
    calc
      _ ≤ ∑ _ ∈ J, exp (-(b*s*j)) := by
        refine sum_le_sum fun Y hy => ?_
        have hj' := (mem_powersetCard.mp hy).2
        by_cases hY : (Y.card:ℝ) ≤ 2*s^2/3
        · have hz : s^2/4 ≤ (Yᶜ.card:ℝ) := by rw [cast_compl];linarith
          have hm : 4*(b*s*Y.card) ≤ (Y.card:ℝ)*Yᶜ.card*p := by
            have aux : 4*(b*s) ≤ (Yᶜ.card:ℝ)*p := by
              nlinarith [mul_le_mul_of_nonneg_right hz hp,mul_le_mul_of_nonneg_right hb hs.le]
            linarith only [mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg (α := ℝ) Y.card)]
          have h := cut_tail A hp hp' (disjoint_compl_right (a := Y)) hm
          rw [← hj']
          simpa only [P,hY,true_and,F] using h
        · simp only [P,hY,false_and,flag_false not_false,avg_const]
          exact (exp_pos _).le
      _ = (N.choose j:ℝ) * exp (-(b*s))^j := by
        rw [sum_const,nsmul_eq_mul,← exp_nat_mul]
        simp [J,N,show -(b*s*j) = (j:ℝ) * -(b*s) by ring]
      _ ≤ (s^2*exp (-(b*s)))^j := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by exact_mod_cast Nat.choose_le_pow N j : (N.choose j:ℝ) ≤ (N:ℝ)^j)
          (pow_le_pow_left₀ (by positivity) hN' j)
      _ ≤ _ := pow_le_of_le_one (by positivity) hsmall (by have := (mem_Icc.mp hj).1;omega)
  refine le_trans (avg_union_bound hp hp' (Icc 1 N) _ Q ?_) ?_
  · intro T h
    unfold Expands at h
    push_neg at h
    obtain ⟨Y,hY,hbad⟩ := h
    have hn : Y.Nonempty := by
      by_contra! hn
      simp [not_nonempty_iff_eq_empty.mp hn,crossCount] at hbad
    exact ⟨Y.card,mem_Icc.mpr ⟨card_pos.mpr hn,card_le_univ Y⟩,Y,rfl,hY,hbad⟩
  refine le_trans (sum_le_sum bound) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ ≤ s^2*(s^2*exp (-(b*s))) := mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = _ := by ring

end Triadic
