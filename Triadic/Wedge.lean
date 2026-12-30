import Triadic.Family

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {E : Edge V} {x y : V} {R T : Cert V}

def arms (E : Edge V) (x : V) := links E {x}

structure Wedge (A : Palette) (E : Edge V) (x : V) (R : Cert V) : Prop where
  pair : E.card = 2
  fresh : x ∉ E
  forest : Forest A (E ∪ {x}) (arms E x) R

theorem arms_card (h : E.card = 2) (hx : x ∉ E) : (arms E x).card = 2 := by
  rw [arms, links_card (disjoint_singleton_right.mpr hx),h,card_singleton]

theorem arm_vertex {f : Edge V} (h : f ∈ arms E x) : x ∈ f := by
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_links.mp h
  rw [mem_singleton.mp hw];simp

theorem arms_pts (E : Edge V) (x : V) : pts (arms E x) ⊆ E ∪ {x} := by
  intro v hv
  obtain ⟨f,hf,hv⟩ := mem_pts.mp hv
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_links.mp hf
  rcases mem_insert.mp hv with h|h
  · exact mem_union_left _ (h.symm ▸ hu)
  · rw [mem_singleton.mp h]
    exact mem_union_right _ hw

namespace Wedge
theorem unique (h : Wedge A E x R) (g : Wedge A E y R) : x = y := by
  by_contra hn
  have hx : E ∉ arms E x := fun h' => h.fresh (arm_vertex h')
  exact h.forest.avoid E h.pair subset_union_left hx y (by simp [g.fresh,Ne.symm hn])
    g.forest.covers

theorem centre (h : Wedge A E x R) : x ∈ support R := by
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (arms E x).card by rw [arms_card h.pair h.fresh]; decide)
  exact in_support (h.forest.covers hf) (arm_vertex hf)

theorem card (h : Wedge A E x R) : R.card = 2*(support R \ E).card := by
  have hs := support_split (support R) E {x} (disjoint_singleton_right.mpr h.fresh)
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr h.centre),card_singleton] at hs
  rw [h.forest.all,arms_card h.pair h.fresh]
  omega

theorem strict (h : Wedge A E x R) (sub : T ⊆ R) (non : T.Nonempty) (ne : T ≠ R) :
    T.card < 2*(support T \ E).card := by
  have hf := h.forest
  have hs := support_split (support T) E {x} (disjoint_singleton_right.mpr h.fresh)
  have hb := hf.bound T sub
  have H := hb
  unfold allowance at H
  have ha := arms_card h.pair h.fresh
  by_cases hx : x ∈ support T
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx),card_singleton] at hs
    have hc := card_le_card (inter_subset_left (s₁ := arms E x) (s₂ := targets T))
    by_contra! he
    have ht : arms E x ∩ targets T = arms E x :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    apply ne
    exact hf.total T sub (by unfold allowance;omega) (inter_eq_left.mp ht)
  · have hi : arms E x ∩ targets T = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro f hf
      exact hx (in_support (mem_inter.mp hf).2 (arm_vertex (mem_inter.mp hf).1))
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hx),card_empty] at hs
    rw [hi,card_empty] at H
    by_contra! he
    obtain ⟨e,he,hsub⟩ := hf.touches T sub (by unfold allowance; rw [hi,card_empty]; omega) non
    exact hx (hsub (arm_vertex he))

theorem inside_coords [Fintype V] (h : Wedge A E x R) : R ⊆ coords V A := by
  rintro ⟨e,r⟩ hr
  exact mem_coords.mpr (h.forest.valid _ hr)

theorem reaches (h : Wedge A E x R) {ω : Set (Trial V)} (hs : ↑R ⊆ ω) :
    ∀ e ∈ arms E x, Obtained A ω e := h.forest.sufficient ω hs

theorem overlap (h : Wedge A E x R) (g : Wedge A E y T) (hne : T ≠ R)
    (shared : (T ∩ R).Nonempty ∨ x = y) :
    2 * (support T \ (E ∪ support R)).card + 1 ≤ (T \ R).card := by
  let D := (support T \ E) ∩ support R
  have hsub : support (T ∩ R) \ E ⊆ D := by
    intro z hz
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨support_mono inter_subset_left hm,hn⟩,
      support_mono inter_subset_right hm⟩
  have hsmall : (T ∩ R).card < 2*D.card := by
    rcases (T ∩ R).eq_empty_or_nonempty with hem|non
    · have hy := shared.resolve_left (by simp [hem])
      subst y
      have hp : 0 < D.card := card_pos.mpr ⟨x,mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨g.centre,h.fresh⟩,h.centre⟩⟩
      rw [hem,card_empty]
      omega
    · have lt : (T ∩ R).card < 2*(support (T ∩ R) \ E).card := by
        by_cases he : T ∩ R = T
        · exact h.strict inter_subset_right non (by rw [he];exact hne)
        · exact g.strict inter_subset_left non he
      exact lt.trans_le (Nat.mul_le_mul_left _ (card_le_card hsub))
  have hd := card_sdiff_add_card_inter (support T \ E) (support R)
  rw [show (support T \ E) \ support R = support T \ (E ∪ support R) by ext;simp;tauto] at hd
  have := card_sdiff_add_card_inter T R
  have := g.card
  unfold D at hsmall
  omega
end Wedge

def scaleCap (A : Palette) (t : ℕ) := 2*(3*A.k+1)^t

def Pool (A : Palette) (E : Edge V) (F : Finset (Cert V)) (K : ℕ) :=
  ∀ R ∈ F, R.card ≤ K ∧ ∃ x, Wedge A E x R

theorem pool_exists [Fintype V] {b y : ℝ} (A : Palette) (he : E.card = 2) (hb : 0 < b)
    (hy : 0 < y) (t : ℕ)
    (hn : y^2+A.k+3+(scaleCap A t:ℝ) ≤ Fintype.card V) :
    ∃ F : Finset (Cert V), Pool A E F (scaleCap A t) ∧
      (A.profile.iter b t)^2 ≤ ∑ R ∈ F, (b/y)^R.card := by
  let Z := univ \ E
  let q := (A.profile.iter b t / y)^2
  have aux : ∀ x ∈ Z, ∃ H : Finset (Cert V),
      (∀ R ∈ H, Wedge A E x R ∧ R.card ≤ scaleCap A t) ∧
      q ≤ ∑ R ∈ H, (b/y)^R.card := by
    intro x hx
    have h := (mem_sdiff.mp hx).2
    have ha := arms_card he h
    have hs : Sound (arms E x) := fun _ hf => links_size (disjoint_singleton_right.mpr h) hf
    have hcost : fuel A (arms E x) (fun _ => t) = scaleCap A t := by
      simp only [fuel,sum_const,smul_eq_mul,ha,scaleCap]
    obtain ⟨F,hF,hq⟩ := forest_family A hb hy _ _ (fun _ => t) hs (arms_pts E x) (by
      rw [hcost,card_union_of_disjoint (disjoint_singleton_right.mpr h),he,card_singleton]
      norm_num
      linarith)
    rw [hcost] at hF
    refine ⟨F,fun R hR => ⟨⟨he,h,(hF R hR).1⟩,(hF R hR).2⟩,?_⟩
    simpa only [demand,prod_const,ha] using hq
  choose! H hH hq using aux
  have dis : (↑Z : Set V).PairwiseDisjoint H := by
    intro x hx y hy hne
    exact disjoint_left.mpr fun R hr ht => hne
      ((hH x hx R hr).1.unique (hH y hy R ht).1)
  refine ⟨Z.biUnion H,?_,?_⟩
  · intro R hR
    obtain ⟨x,hx,hr⟩ := mem_biUnion.mp hR
    exact ⟨(hH x hx R hr).2,x,(hH x hx R hr).1⟩
  · rw [sum_biUnion dis]
    apply le_trans _ (sum_le_sum hq)
    rw [sum_const,nsmul_eq_mul]
    have hs : (Z.card:ℝ)+2 = Fintype.card V := by
      have ha := (card_sdiff_add_card_eq_card (subset_univ E)).trans card_univ
      rw [he] at ha
      exact_mod_cast ha
    have hy' : y^2 ≤ (Z.card:ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) A.k,Nat.cast_nonneg (α := ℝ) (scaleCap A t)]
    unfold q
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < y^2),mul_comm]
    exact mul_le_mul_of_nonneg_right hy' (sq_nonneg _)

end Triadic
