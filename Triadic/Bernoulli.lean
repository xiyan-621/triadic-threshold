import Triadic.Lower

/-! The actual finite product law. No asymptotic independence assumption. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Triadic

variable {α : Type}

/-- Probability mass for a set of enabled coordinates. -/
def mass (I : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  if S ⊆ I then (∏ _i ∈ S, p) * ∏ _i ∈ I \ S, (1-p) else 0

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) (I S : Finset α) :
    0 ≤ mass I p S := by
  unfold mass
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr h)
  · exact le_rfl

theorem joint (I T : Finset α) (p : ℝ) (ht : T ⊆ I) :
    ∑ S ∈ I.powerset.filter (T ⊆ ·), mass I p S = p ^ T.card := by
  let f := fun i => if i ∈ T then (0:ℝ) else 1-p
  calc
    _ = ∑ S ∈ I.powerset, (∏ _i ∈ S, p) * ∏ i ∈ I \ S, f i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S hS
      by_cases h : T ⊆ S
      · rw [if_pos h,mass,if_pos (mem_powerset.mp hS)]
        congr 1
        exact prod_congr rfl fun i hi => (if_neg (fun hit => (mem_sdiff.mp hi).2 (h hit))).symm
      · obtain ⟨i,hi,hh⟩ := not_subset.mp h
        rw [if_neg h, prod_eq_zero (mem_sdiff.mpr ⟨ht hi,hh⟩) (show f i = 0 from if_pos hi),
          mul_zero]
    _ = ∏ i ∈ I, if i ∈ T then p else 1 := by
      rw [← prod_add (fun _ => p) f]
      apply prod_congr rfl
      intro i _
      unfold f
      split <;> ring
    _ = _ := by rw [prod_ite_mem I T (fun _ => p),inter_eq_right.mpr ht,prod_const]

theorem joint_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (I T : Finset α)
    (ht : T ⊆ I) (B : Finset (Finset α)) (sub : ∀ S ∈ B, T ⊆ S) :
    ∑ S ∈ B, mass I p S ≤ p ^ T.card := by
  calc
    _ = ∑ S ∈ B.filter (· ⊆ I), mass I p S := by
      rw [sum_filter]
      exact sum_congr rfl fun S _ => by
        by_cases h : S ⊆ I
        · rw [if_pos h]
        · rw [if_neg h,mass,if_neg h]
    _ ≤ ∑ S ∈ I.powerset.filter (T ⊆ ·), mass I p S :=
      sum_le_sum_of_subset_of_nonneg (fun S h => mem_filter.mpr
        ⟨mem_powerset.mpr (mem_filter.mp h).2,sub S (mem_filter.mp h).1⟩)
          fun _ _ _ => mass_nonneg hp hp' _ _
    _ = _ := joint I T p ht

theorem mass_one (I : Finset α) (p : ℝ) : ∑ S ∈ I.powerset, mass I p S = 1 := by
  simpa using joint I ∅ p (empty_subset _)

variable {V : Type} [Fintype V] {A : Palette}

def coords (V : Type) [Fintype V] (A : Palette) : Finset (Trial V) :=
  (allPairs V).biUnion fun e => (menu A e univ).image fun r => (e,r)

@[simp] theorem mem_coords {e : Edge V} {r : Choice V} :
    (e,r) ∈ coords V A ↔ Legal A e r := by
  constructor
  · intro h
    obtain ⟨f,hf,hr⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,eq⟩ := mem_image.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ((mem_menu (mem_allPairs.mp hf)).mp hs).1
  · intro h
    exact mem_biUnion.mpr ⟨e,mem_allPairs.mpr h.1,
      mem_image.mpr ⟨r,(mem_menu h.1).mpr ⟨h,subset_univ _⟩,rfl⟩⟩

theorem bernoulli_cylinders {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Cylinders A p (mass (coords V A) p) (fun S => (S : Set (Trial V))) := by
  intro B G a hv hall
  let I := coords V A
  let T := G.image fun e => (e,a e)
  have hT : T ⊆ I := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_coords.mpr (hv e he)
  have hcard : T.card = G.card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  rw [← hcard]
  apply joint_le hp hp' I T hT B
  intro S hS x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact hall S hS e he

def probability (V : Type) [Fintype V] (A : Palette) (p : ℝ) : ℝ :=
  ∑ ω ∈ (coords V A).powerset.filter (fun ω : Finset (Trial V) => Propagates A (ω : Set (Trial V))),
    mass (coords V A) p ω

theorem probability_bounds (V : Type) [Fintype V] (A : Palette) {p : ℝ}
    (h : 0 ≤ p) (h' : p ≤ 1) : probability V A p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun _ _ => mass_nonneg h h' _ _,?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    mass_nonneg h h' _ _) (mass_one _ p).le

def chance (A : Palette) (c : ℝ) (n : ℕ) :=
  probability (Fin (n-A.k)) A (c/Real.sqrt n)

/-- The subcritical half, for exactly n−k ordinary vertices and the
Bernoulli product law of the independent distinguished-spine model. -/
theorem subcritical_zero (A : Palette) {c : ℝ} (hc : 0 < c) (hl : c < A.profile.critical) :
    Tendsto (chance A c) atTop (𝓝 0) := by
  have good : ∀ᶠ n : ℕ in atTop, c/Real.sqrt n ∈ Set.Icc (0:ℝ) 1 := by
    have h := (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop c)
    filter_upwards [h] with n hn
    change c ≤ Real.sqrt n at hn
    exact ⟨by positivity,(div_le_one (hc.trans_le hn)).mpr hn⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [good] with n hn
    exact ha.trans_le (probability_bounds _ _ hn.1 hn.2).1
  · intro ε hε
    filter_upwards [lower_uniform A hc hl hε,good,eventually_ge_atTop (A.k+2)] with n h hn hn'
    let u : Fin (n-A.k) := ⟨0,by omega⟩
    let v : Fin (n-A.k) := ⟨1,by omega⟩
    have ne : u ≠ v := by intro eq; have := congrArg Fin.val eq; simp [u,v] at this
    apply h ({u,v} : Edge _) (card_eq_two.mpr ⟨u,v,ne,rfl⟩) (by simp)
      _ _ _ (mass_nonneg hn.1 hn.2 _) (bernoulli_cylinders hn.1 hn.2)
    exact fun _ hi => (mem_filter.mp hi).2
end Triadic
