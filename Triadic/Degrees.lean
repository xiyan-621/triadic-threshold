import Triadic.Supply

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S : Cert V}
  {G : Graph V} {p s b R L D : ℝ} {x y : V}

structure GapConstants (A : Palette) (b R L D : ℝ) : Prop where
  pos : 0 < b
  slope : 0 < R
  gain : 1 ≤ b^2 * R
  limit : 2*(A.k:ℝ) ≤ L
  offset : 4*R*A.k.factorial ≤ L
  cap : 8*b*R*L+1 ≤ D

structure GapScale (A : Palette) (b L D s : ℝ) : Prop where
  one : 1 ≤ s
  k : 6*(A.k:ℝ) ≤ s
  fact : 10*(A.k.factorial:ℝ) < b*s
  base : 2 ≤ b*s
  cut : 2*L ≤ b*s
  large : 12*D ≤ s
  sep : D+1 < s

def high (s : ℝ) (G : Graph V) : Finset V :=
  univ.filter fun x => 2*s^2/3 < ((row G x).card:ℝ)

@[simp] theorem mem_high : x ∈ high s G ↔ 2*s^2/3 < ((row G x).card:ℝ) := by
  simp [high]

theorem cross_vacant (hg : Sound G) (x : V) :
    crossCount G (row G x)ᶜ (row G x) =
      (row G x).card + crossCount G (vacant G x) (row G x) := by
  have eq : (row G x)ᶜ = insert x (vacant G x) := by
    ext y
    by_cases h : y = x
    · simp [h,row_self hg]
    · simp [h]
  rw [eq,crossCount,sum_insert (by simp),inter_self,crossCount]

theorem low_arithmetic (hb : 0 < b) (hr : 0 < R) (hs : 0 < s)
    (hg : 1 ≤ b^2*R) (hc : 8*b*R*L+1 ≤ D) (ht : 2 ≤ b*s)
    {d : ℝ} (hd : 0 ≤ d)
    (hu : 8*b*R*(b*s*d-d-L*s^2) ≤ s*(d+s)) : d ≤ D*s := by
  have hl : b*s*d/2 ≤ b*s*d-d := by linarith only [mul_le_mul_of_nonneg_right ht hd]
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*b*R by positivity)
  have h2 := mul_le_mul_of_nonneg_right hg (show 0 ≤ s*d by positivity)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h1,h2,hu,mul_le_mul_of_nonneg_right hc (sq_nonneg s),
    show 0 ≤ s*d by positivity]

theorem low_degree (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (t : GapScale A b L D s) (hn : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 16*b ≤ p*s) (hc : Controlled A p s (graph A S))
    (he : Expands b s (graph A S)) (hx : x ∉ high s (graph A S)) :
    ((row (graph A S) x).card:ℝ) ≤ D*s := by
  have hs := lt_of_lt_of_le one_pos t.one
  have hu := supply_bound hk h.slope h.limit h.offset hs h.pos hp hc
    (Subset.refl (vacant (graph A S) x))
  have hd := he _ (le_of_not_gt (mt mem_high.mpr hx))
  rw [cross_comm,cross_vacant (graph_sound A S)] at hd
  have hn' := (Nat.cast_le.mpr (card_le_univ (vacant (graph A S) x))).trans hn
  apply low_arithmetic h.pos h.slope hs h.gain h.cap t.base (Nat.cast_nonneg _)
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ (by have := h.pos;have := h.slope;positivity)
  linarith only [hd,mul_le_mul_of_nonneg_left hn' ((show 0 ≤ 2*(A.k:ℝ) by positivity).trans h.limit)]

theorem high_pair (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (t : GapScale A b L D s) (hn : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 16*b ≤ p*s) (hc : Controlled A p s (graph A S))
    (hx : x ∈ high s (graph A S)) (hy : y ∈ high s (graph A S)) (hxy : x ≠ y) :
    y ∈ row (graph A S) x := by
  by_contra hmiss
  let X := row (graph A S) x
  let Y := row (graph A S) y
  have hs := lt_of_lt_of_le one_pos t.one
  have hsq : s ≤ s^2 := by nlinarith [t.one]
  have hi : s^2/3 ≤ ((common A S {x,y}).card:ℝ) := by
    rw [common_rows]
    have eq := congrArg Nat.cast (α := ℕ) (β := ℝ) (card_union_add_card_inter X Y)
    simp only [Nat.cast_add] at eq
    change _ ≤ ((X ∩ Y).card:ℝ)
    have hx' : 2*s^2/3 < (X.card:ℝ) := mem_high.mp hx
    have hy' : 2*s^2/3 < (Y.card:ℝ) := mem_high.mp hy
    linarith only [hx',hy',eq,(Nat.cast_le.mpr (card_le_univ (X ∪ Y))).trans hn]
  have hk' : (2:ℝ) ≤ A.k := by exact_mod_cast hk
  have ha := offers_lower S {x,y} hk (u := s^2/6)
    (by linarith [t.k]) (by linarith [t.k])
  have hv := offers_remain (A := A) (S := S) (x := x) (y := y)
    (mem_vacant.mpr ⟨hxy.symm,hmiss⟩)
  have hu : 8*b*(offers A S A.k {x,y}).card ≤ s*(s^2+s) := by
    have hn' := (Nat.cast_le.mpr (card_le_univ (row (graph A S) x))).trans hn
    have hp' : 0 ≤ p*s := (show 0 ≤ 16*b by have := h.pos;positivity).trans hp
    have hh := mul_le_mul hp (Nat.cast_le.mpr (card_le_card hv))
      (Nat.cast_nonneg (α := ℝ) _) hp'
    linarith only [hh,mul_le_mul_of_nonneg_left (hc x) hs.le,
      mul_le_mul_of_nonneg_left hn' hs.le]
  have hu' : 8*b*(offers A S A.k {x,y}).card ≤ 2*s^3 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hsq hs.le]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*b by have := h.pos;positivity),
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) A.k.factorial),
    mul_lt_mul_of_pos_right t.fact (show 0 < s^3 by positivity),
    show 0 ≤ b*s^4 by have := h.pos; positivity]

end Triadic
