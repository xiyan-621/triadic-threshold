import Triadic.Tail
import Triadic.Base

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {e f : Edge V}
  {S T : Cert V} {x y z : V} {j : ℕ}

@[simp] theorem mem_common : z ∈ common A S e ↔
    z ∉ e ∧ ∀ x ∈ e, Obtained A ↑S {x,z} := by
  simp only [common,mem_filter,mem_sdiff,mem_univ,true_and]
  refine and_congr_right fun _ => ⟨fun h x hx =>
    h _ (mem_links.mpr ⟨x,hx,z,mem_singleton_self _,rfl⟩),?_⟩
  intro h g hg
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_links.mp hg
  rw [mem_singleton.mp hw]
  exact h _ hu

theorem common_pair : z ∈ common A S {x,y} ↔
    z ∉ ({x,y} : Edge V) ∧ Obtained A ↑S {x,z} ∧ Obtained A ↑S {y,z} := by
  rw [mem_common]
  simp

/-- Still available trials in a new independent layer, using colour zero. -/
def offers (A : Palette) (S : Cert V) (j : ℕ) (e : Edge V) : Cert V :=
  ((common A S e).powersetCard j).image fun W => (e,W,0)

theorem offers_card (A : Palette) (S : Cert V) (j : ℕ) (e : Edge V) :
    (offers A S j e).card = (common A S e).card.choose j := by
  unfold offers
  rw [card_image_of_injective _ (by intro a b h; simpa using h),card_powersetCard]

theorem spine_of_offer {i : Trial V} (hi : i ∈ offers A S j e) : i.1 = e := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hi
  rfl

theorem offers_disjoint (A : Palette) (S : Cert V) (j : ℕ) (hne : e ≠ f) :
    Disjoint (offers A S j e) (offers A S j f) :=
  disjoint_left.mpr fun _ h h' => hne ((spine_of_offer h).symm.trans (spine_of_offer h'))

theorem offers_sub (S : Cert V) (he : e.card = 2) (hj : j ≤ A.k) (hc : 0 < A.colours j) :
    offers A S j e ⊆ coords V A := by
  intro i hi
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,hw⟩ := mem_powersetCard.mp hW
  exact mem_coords.mpr ⟨he,disjoint_left.mpr fun _ hx hz =>
    (mem_common.mp (hs hz)).1 hx,hw ▸ hj,hw ▸ hc⟩

theorem offer_get (he : e.card = 2) (hj : j ≤ A.k) (hc : 0 < A.colours j)
    (hh : touches (offers A S j e) T) : Obtained A ↑(S ∪ T) e := by
  obtain ⟨i,hi,hit⟩ := touches_iff.mp hh
  have hl := offers_sub S he hj hc hi
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hi
  refine Obtained.grow (mem_coords.mp hl) (mem_union_right S hit) ?_
  intro g hg
  obtain ⟨u,hu,w,hw,rfl⟩ := mem_links.mp hg
  exact ((mem_common.mp ((mem_powersetCard.mp hW).1 hw)).2 u hu).mono
    (coe_subset.mpr subset_union_left)

theorem offers_lower (S : Cert V) (e : Edge V) (hk : 2 ≤ A.k)
    {u : ℝ} (hu : 1 ≤ u) (h : u + A.k ≤ ((common A S e).card:ℝ)) :
    u^2 ≤ (A.k.factorial:ℝ) * (offers A S A.k e).card := by
  have h0 : 0 < u := by linarith
  have b := falling_bound (sqrt_pos.mpr h0) (j := A.k) (N := (common A S e).card)
    (by rw [sq_sqrt h0.le]; exact h)
  rw [sq_sqrt h0.le,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at b
  rw [offers_card]
  exact (pow_le_pow_right₀ hu hk).trans b

def Large (A : Palette) (r : ℝ) :=
  16 ≤ r ∧ 16 * A.k ≤ r^2 ∧ 1024 * (A.k.factorial:ℝ) ≤ r^2

theorem Large.double {r : ℝ} (hr : Large A r) : Large A (2*r) := by
  obtain ⟨h₁,h₂,h₃⟩ := hr
  exact ⟨by linarith,by nlinarith,by nlinarith⟩

theorem growth_supply {r : ℝ} (hk : 2 ≤ A.k) (hr : Large A r)
    (h : r^2/8 ≤ ((common A S e).card:ℝ)) :
    4*r^2 ≤ ((offers A S A.k e).card:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := hr
  have hc := offers_lower S e hk (u := r^2/16) (by nlinarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.k.factorial by positivity)
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg r)]) hc

end Triadic
