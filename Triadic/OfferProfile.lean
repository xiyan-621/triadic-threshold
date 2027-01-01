import Triadic.Checkpoint

/-! # Exact one-round form of the two-hub rule -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {G : Graph V} {S I : Cert V} {e : Edge V}
  {A : Palette} {x y : V} {p : ℝ}

def r4 := full 2 (by decide)
def bookCount (d : ℝ) := 1+2*d+d*(d-1)/2

theorem offered_none (A : Palette) (G : Graph V) (he : e.card ≠ 2) :
    offered A G e = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  rintro ⟨f,r⟩ hi
  obtain ⟨hf,heq,_⟩ := mem_filter.mp hi
  exact he ((congrArg Finset.card heq.symm).trans (mem_coords.mp hf).1)

theorem offered_count (A : Palette) (G : Graph V) (he : e.card = 2) :
    (offered A G e).card =
      ∑ j ∈ Icc 0 A.k, (neighboursOf G e).card.choose j * A.colours j := by
  have heq : offered A G e = (menu A e (neighboursOf G e)).image (Prod.mk e) := by
    ext ⟨f,r⟩
    constructor
    · intro hf
      obtain ⟨hf,ha,hb⟩ := mem_filter.mp hf
      change f = e at ha
      subst f
      exact mem_image.mpr ⟨r,(available_iff he).mpr ⟨mem_coords.mp hf,hb⟩,rfl⟩
    intro hf
    obtain ⟨s,hs,h⟩ := mem_image.mp hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨hc,ht⟩ := (available_iff he).mp hs
    exact mem_filter.mpr ⟨mem_coords.mpr hc,rfl,ht⟩
  have hs : neighboursOf G e \ e = neighboursOf G e := by
    ext w
    simp [neighboursOf]
    tauto
  rw [heq,card_image_of_injective _ (by intro a b hh; exact (Prod.mk.inj hh).2),
    menu,card_biUnion (groups_disjoint _ _ _)]
  exact sum_congr rfl fun j _ => by
    rw [groups,card_product,hs,card_powersetCard,card_range]

theorem cast_two_choices (m : ℕ) :
    (m.choose 2:ℝ) = (m:ℝ)*(m-1)/2 := by
  rcases m with _|m
  · simp
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  have hh : (m+1).choose 2 * 2 = (m+1)*m := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.div_mul_cancel]
    rw [mul_comm]
    exact (Nat.even_mul_succ_self m).two_dvd
  push_cast
  rw [add_sub_cancel_right]
  exact_mod_cast hh

theorem r4_offer {e : Edge V} (he : e.card = 2) :
    ((offered r4 G e).card:ℝ) = bookCount (neighboursOf G e).card := by
  have hi : Icc (0:ℕ) r4.k = {0,1,2} := by decide
  rw [offered_count _ _ he,hi]
  norm_num [r4,full,bookCount,cast_two_choices]
  ring

theorem r4_pair (hg : Sound G) (hxy : x ≠ y) :
    ((offered r4 G {x,y}).card:ℝ) = bookCount (co G x y) := by
  rw [r4_offer (card_pair hxy),co_card hg]

def response (p : ℝ) (G : Graph V) (e : Edge V) := odds p (offered r4 G e).card

theorem processed_edge (hs : Processed r4 G S I) (hg : G ⊆ graph r4 S)
    (hl : Limited r4 G I) (p : ℝ) (e : Edge V) :
    flag (e ∈ graph r4 S) = innovation r4 p S I e +
      (1-flag (e ∈ graph r4 S))*response p G e := by
  by_cases he : e ∈ graph r4 S
  · simp [innovation,he]
  rw [innovation,if_neg he,hs.exact hg hl he,flag_false he,response]
  ring

theorem side_le (hl : Limited r4 G I) (hg : Sound G) (x y : V) :
    sideCost r4 I (graph r4 S) x y ≤
      ∑ z, adj (graph r4 S) y z * bookCount (co G x z) := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (flag_nn _)
  by_cases hx : x = z
  · have he : ({x,z} : Edge V).card ≠ 2 := by simp [hx]
    have hh := card_le_card (hl.sub {x,z})
    rw [offered_none _ _ he,card_empty] at hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,bookCount]
    have hh' : 0 ≤ co G x z := sum_nonneg fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)
    nlinarith
  rw [← r4_pair hg hx]
  exact Nat.cast_le.mpr (card_le_card (hl.sub _))

end Triadic
