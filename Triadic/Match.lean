import Triadic.Outside

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {B X : Finset V} {e : Edge V}
  {r : Choice V} {G : Graph V} {R : Cert V} {s c H δ : ℝ} {m M D : ℕ}

/-- A fixed set of marked trials has at most one trial for each spine. -/
def distinctSpines (R : Cert V) : Prop := Set.InjOn Prod.fst (↑R : Set (Trial V))

def toll (p : ℝ) (R : Cert V) (e : Edge V) (r : Choice V) :=
  if (e,r) ∈ R then 1 else p

theorem toll_nn (hp : 0 ≤ c) (R : Cert V) (e : Edge V) (r : Choice V) :
    0 ≤ toll c R e r := by unfold toll;split <;> positivity

theorem unique_match (h : distinctSpines R) (e : Edge V) (I : Finset (Choice V)) :
    (I.filter fun r => (e,r) ∈ R).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr t ht
  exact (Prod.mk.inj (h (mem_filter.mp hr).2 (mem_filter.mp ht).2 rfl)).2

theorem matched_sub (hx : support R ⊆ X) (h : (e,r) ∈ R) : e ⊆ X ∧ r.1 ⊆ X := by
  have hv : e ∪ r.1 ⊆ X := fun _ hu => hx (mem_biUnion.mpr ⟨(e,r),h,hu⟩)
  exact ⟨subset_union_left.trans hv,subset_union_right.trans hv⟩

variable [Fintype V] (u : BookBudget V A s c H δ M D)

namespace BookBudget
include u

theorem uniform_charge (B : Finset V) (hx : X.card ≤ D) :
    ∑ r ∈ menu A ∅ (univ \ B), weightPage s H X r.1 ≤ charge A H D :=
  marked_sum _ u.pos u.bound ((Nat.cast_le.mpr (card_le_univ _)).trans u.size) hx

theorem append_page (hm : m ≤ M) (l : ℕ) (h : Expansion A B G e r) (X : Finset V) :
    units A c s m (l + outside X (links e r.1)) ≤
      units A c s m l * weightPage s H X r.1 := by
  have hh := one_pos.trans_le u.bound
  have hn := div_nonneg hh.le u.pos.le
  have ht := (div_le_one u.pos).mpr u.scale
  refine le_trans (units_append u.rate.le u.pos hm u.maxMass _ _) ?_
  apply mul_le_mul_of_nonneg_left _ (units_nn A u.rate.le u.pos _ _)
  rw [page_split]
  exact (pow_le_pow_of_le_one hn ht (outside_links h.legal.2.1 h.legal.1)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ u.bound)))

theorem append_hit (hm : m ≤ M) (l : ℕ) (h : Expansion A B G e r)
    (hl : ¬e ⊆ X) (hw : (r.1 ∩ X).Nonempty) :
    units A c s m (l + outside X (links e r.1)) ≤
      units A c s m l * ((1/s)*weightPage s H X r.1) := by
  have hh := one_pos.trans_le u.bound
  have hs := u.pos
  have hn := div_nonneg hh.le hs.le
  have ht := (div_le_one hs).mpr u.scale
  refine le_trans (units_append u.rate.le hs hm u.maxMass _ _) ?_
  apply mul_le_mul_of_nonneg_left _ (units_nn A u.rate.le hs _ _)
  apply le_trans (pow_le_pow_of_le_one hn ht (outside_hit h.legal.2.1 h.legal.1 hl hw))
  have h₁ : H ≤ (H^2)^(r.1 ∩ X).card := by
    rw [← pow_mul]
    have := card_pos.mpr hw
    exact le_self_pow₀ u.bound (by omega)
  rw [page_split,pow_succ]
  calc
    _ ≤ (H/s)^(2*(r.1 \ X).card)*((H^2)^(r.1 ∩ X).card/s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hs.le) (by positivity)
    _ = _ := by ring

end BookBudget
end Triadic
