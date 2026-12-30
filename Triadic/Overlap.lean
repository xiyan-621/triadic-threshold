import Triadic.Wedge

/-! A uniform bound for overlapping pairs of certificates. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {K n : ℕ} {E : Edge V} {F : Finset (Cert V)}
    {R T : Cert V}

def related (E : Edge V) (R T : Cert V) : Prop :=
  T ≠ R ∧ ((T ∩ R).Nonempty ∨
    ∃ x ∉ E, arms E x ⊆ targets R ∧ arms E x ⊆ targets T)

def neighbours (E : Edge V) (F : Finset (Cert V)) (R : Cert V) :=
  F.filter (related E R)

/-- A wedge certificate has just one centre among all targets. -/
theorem Wedge.only {x y : V} (h : Wedge A E x R) (hy : y ∉ E)
    (hy' : arms E y ⊆ targets R) : x = y := by
  by_contra hn
  exact h.forest.avoid E h.pair subset_union_left (fun h' => h.fresh (arm_vertex h'))
    y (by simp [hy,Ne.symm hn]) hy'

theorem pool_overlap (P : Pool A E F K) (hR : R ∈ F) (hT : T ∈ neighbours E F R) :
    2*(support T \ (E ∪ support R)).card+1 ≤ (T \ R).card := by
  obtain ⟨x,hx⟩ := (P _ hR).2
  obtain ⟨ht,hn,h⟩ := mem_filter.mp hT
  obtain ⟨y,hy⟩ := (P _ ht).2
  apply hx.overlap hy hn
  rcases h with h|⟨z,hz,ha,hb⟩
  · exact .inl h
  · exact .inr ((hx.only hz ha).trans (hy.only hz hb).symm)

def maxC (A : Palette) := (range (A.k+1)).sup A.colours

def boxes (A : Palette) (D : Finset V) :=
  (D.powerset ×ˢ (D.powerset ×ˢ range (maxC A))).powerset

def boxBound (A : Palette) (K : ℕ) :=
  2 ^ (2^(2+2*K) * (2^(2+2*K) * maxC A))

theorem restrict_box {D : Finset V} (P : Pool A E F K) (hT : T ∈ F) (h : support T ⊆ D) :
    T ∈ boxes A D := by
  obtain ⟨x,hx⟩ := (P _ hT).2
  apply mem_powerset.mpr
  intro t ht
  have l := hx.forest.valid _ ht
  have sub : t.1 ∪ t.2.1 ⊆ D := fun v hv => h (mem_biUnion.mpr ⟨_,ht,hv⟩)
  exact mem_product.mpr ⟨mem_powerset.mpr (subset_union_left.trans sub),
    mem_product.mpr ⟨mem_powerset.mpr (subset_union_right.trans sub),
      mem_range.mpr (l.2.2.2.trans_le (le_sup (f := A.colours)
        (mem_range.mpr (Nat.lt_succ_of_le l.2.2.1))))⟩⟩

theorem box_size (A : Palette) (D : Finset V) (h : D.card ≤ 2+2*K) :
    (boxes A D).card ≤ boxBound A K := by
  simp only [boxes,boxBound,card_powerset,card_product,card_range]
  have hh := Nat.pow_le_pow_right (by decide : 2>0) h
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ hh))

theorem pool_size (P : Pool A E F K) (hR : R ∈ F) :
    (E ∪ support R).card ≤ 2+K := by
  obtain ⟨hr,x,hx⟩ := P R hR
  rw [union_comm,← card_sdiff_add_card,hx.pair]
  have := hx.card
  omega

section
variable [Fintype V]

theorem shell_size (P : Pool A E F K) (hR : R ∈ F) (a : ℕ) (ha : a ≤ K)
    (hv : Fintype.card V ≤ n) :
    ((neighbours E F R).filter (fun T => (support T \ (E ∪ support R)).card = a)).card ≤
      n^a * boxBound A K := by
  let B := E ∪ support R
  let I : Finset (Finset V) := univ.powersetCard a
  let J := fun W : Finset V => boxes A (B ∪ W)
  have sub : (neighbours E F R).filter (fun T => (support T \ B).card = a) ⊆ I.biUnion J := by
    intro T ht
    obtain ⟨h,hh⟩ := mem_filter.mp ht
    refine mem_biUnion.mpr ⟨support T \ B,mem_powersetCard.mpr ⟨subset_univ _,hh⟩,
      restrict_box P (mem_filter.mp h).1 ?_⟩
    intro x hx
    by_cases hm : x ∈ B
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hm⟩)
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul I J (boxBound A K) ?_).trans
  · dsimp [I]
    rw [card_powersetCard,card_univ]
    exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hv _))
  · intro W hw
    apply box_size
    have := (mem_powersetCard.mp hw).2
    have hB : B.card ≤ 2+K := pool_size P hR
    exact (card_union_le _ _).trans (by omega)

def overlapCost (A : Palette) (K : ℕ) (c : ℝ) :=
  (boxBound A K : ℝ) * ∑ a ∈ range (K+1), c^(2*a+1)

theorem overlap_estimate (P : Pool A E F K) (hR : R ∈ F)
    (hv : Fintype.card V ≤ n) (hn : 0 < n)
    {c : ℝ} (hc : 0 ≤ c) (hp : c/Real.sqrt n ≤ 1) :
    ∑ T ∈ neighbours E F R, (c/Real.sqrt n)^(T \ R).card ≤
    overlapCost A K c / Real.sqrt n := by
  let p := c / Real.sqrt n
  let m := fun T : Cert V => (support T \ (E ∪ support R)).card
  have H : ∀ T ∈ neighbours E F R, m T ∈ range (K+1) := by
    intro T ht
    have h := pool_overlap P hR ht
    have hs := (card_le_card (sdiff_subset : T \ R ⊆ T)).trans (P T (mem_filter.mp ht).1).1
    unfold m
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (g := m) H,overlapCost,mul_sum, div_eq_mul_inv (∑ i ∈ range (K+1), _),sum_mul]
  apply sum_le_sum
  intro a ha
  have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
  let S := (neighbours E F R).filter fun T => m T = a
  have pp : 0 ≤ p := by unfold p; positivity
  calc
    _ ≤ ∑ _T ∈ S, p^(2*a+1) := by
      apply sum_le_sum
      intro T ht
      obtain ⟨hh,eq⟩ := mem_filter.mp ht
      apply pow_le_pow_of_le_one pp hp
      rw [← eq]
      exact pool_overlap P hR hh
    _ ≤ (n:ℝ)^a * boxBound A K * p^(2*a+1) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg pp _)
      exact_mod_cast shell_size P hR a ha' hv
    _ = _ := by
      unfold p
      rw [div_pow,pow_succ (Real.sqrt n),pow_mul (Real.sqrt n),Real.sq_sqrt (by positivity)]
      field_simp
      ring
end
end Triadic
