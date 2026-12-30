import Triadic.Books

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V α : Type} [Fintype V] {A : Palette} {r p q n : ℝ}
  {S T : Cert V} {x y z : V} {Z : Finset V}

theorem sum_flag_card (B : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ B, flag (P x) = ((B.filter P).card:ℝ) := by
  calc
    _ = ∑ _ ∈ B.filter P, (1:ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h,flag]
    _ = _ := by simp

theorem two_touches [DecidableEq α] (J K : Finset α) :
    Depends (J ∪ K) (fun T => flag (touches J T ∧ touches K T)) := by
  intro S T h
  simp only [flag_and]
  exact congrArg₂ (· * ·) (touches_dep J S T (fun i hi => h i (mem_union_left K hi)))
    (touches_dep K S T (fun i hi => h i (mem_union_right J hi)))

theorem two_touches_lower {J K I : Finset α} (hd : Disjoint J K)
    (hq : 0 ≤ q) (hJ : q ≤ avg I p (fun T => flag (touches J T)))
    (hK : q ≤ avg I p (fun T => flag (touches K T))) :
    q^2 ≤ avg I p (fun T => flag (touches J T ∧ touches K T)) := by
  simp only [flag_and]
  rw [(touches_dep J).factor (touches_dep K) hd,sq]
  exact mul_le_mul hJ hK hq (hq.trans hJ)

theorem wedge_disjoint (A : Palette) (S : Cert V) (x y : V)
    (hd : Disjoint ({x,y} : Edge V) Z) :
    (↑Z : Set V).PairwiseDisjoint (fun z =>
      offers A S A.k {x,z} ∪ offers A S A.k {y,z}) := by
  intro u _ v hv huv
  apply disjoint_left.mpr
  intro i hi hi'
  have sp : ∀ w : V, i ∈ offers A S A.k {x,w} ∪ offers A S A.k {y,w} →
      ∃ a ∈ ({x,y} : Edge V), i.1 = ({a,w} : Edge V) := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · exact ⟨x,by simp,spine_of_offer h⟩
    · exact ⟨y,by simp,spine_of_offer h⟩
  obtain ⟨a,ha,h₁⟩ := sp u hi
  obtain ⟨b,_,h₂⟩ := sp v hi'
  exact huv (links_disjoint_pair hd ha hv (h₁.symm.trans h₂)).2

theorem growth_one (hk : 2 ≤ A.k) (hr : Large A r) (hl : 0 < n)
    (hlo : p = 1/r/n) (hhi : p ≤ 1) (hsmall : r < n/4)
    {e : Edge V} (he : e.card = 2)
    (h : r^2/8 ≤ ((common A S e).card:ℝ)) :
    2*r/n ≤ avg (coords V A) p (fun T => flag (touches (offers A S A.k e) T)) := by
  have hp : 0 < r := by linarith [hr.1]
  refine touch_lower (offers_sub S he le_rfl A.top) hhi
    (by positivity) (by rw [div_le_iff₀ hl]; linarith) ?_
  rw [hlo]
  calc
    _ = (4*r^2) * (1/r/n) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (growth_supply hk hr h) (by positivity)

/-- One fresh layer doubles the scale r for an individual root pair. -/
theorem growth_pair (hk : 2 ≤ A.k) (hr : Large A r) (hn : 0 < n)
    (hlo : p = 1/r/n) (hhi : p ≤ 1) (hsmall : r < n/4)
    (hxy : x ≠ y) (hd : Disjoint ({x,y} : Edge V) Z) (hz : n^2/2 ≤ (Z.card:ℝ))
    (hgood : ∀ z ∈ Z, ∀ a ∈ ({x,y} : Edge V), r^2/8 ≤ ((common A S {a,z}).card:ℝ)) :
    avg (coords V A) p (fun T => flag (((common A (S ∪ T) {x,y}).card:ℝ) < (2*r)^2/8)) ≤
      exp (-((2*r)^2/8)) := by
  have hp : 0 < r := by linarith [hr.1]
  let P := fun z T => touches (offers A S A.k {x,z}) T ∧ touches (offers A S A.k {y,z}) T
  refine low_tail Z _ P _ (q := (2*r/n)^2) (by rw [hlo]; positivity) hhi (by positivity)
    (fun _ _ => two_touches _ _) (wedge_disjoint A S x y hd) ?_ ?_ ?_
  · intro z hz'
    have hx : x ∈ ({x,y} : Edge V) := by simp
    have hy : y ∈ ({x,y} : Edge V) := by simp
    have hc : ∀ a ∈ ({x,y} : Edge V), ({a,z} : Edge V).card = 2 :=
      fun a ha => card_pair (fun eq => (disjoint_left.mp hd ha) (eq.symm ▸ hz'))
    have he : ({x,z} : Edge V) ≠ {y,z} :=
      fun eq => hxy (links_disjoint_pair hd hx hz' eq).1
    exact two_touches_lower (offers_disjoint _ _ _ he) (by positivity)
      (growth_one hk hr hn hlo hhi hsmall (hc x hx) (hgood z hz' x hx))
      (growth_one hk hr hn hlo hhi hsmall (hc y hy) (hgood z hz' y hy))
  · intro T hT
    rw [sum_flag_card]
    apply le_trans _ (le_of_lt hT)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z h
    obtain ⟨hz',h₁,h₂⟩ := mem_filter.mp h
    have hne : z ∉ ({x,y} : Edge V) := disjoint_right.mp hd hz'
    have hc : ∀ a ∈ ({x,y} : Edge V), ({a,z} : Edge V).card = 2 :=
      fun a ha => card_pair (fun eq => hne (eq ▸ ha))
    have top : 0 < A.colours A.k := A.top
    exact common_pair.mpr ⟨hne,offer_get (hc x (by simp)) le_rfl top h₁,
      offer_get (hc y (by simp)) le_rfl top h₂⟩
  · calc
      _ = n^2/2 * (2*r/n)^2 := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by positivity)

end Triadic
