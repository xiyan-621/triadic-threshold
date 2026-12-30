import Triadic.Balance

/-! Deterministic estimates for the first moment of a forest family.
The scale y is chosen slightly below sqrt(n). -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette}

def fuel (A : Palette) (G : Graph V) (d : Edge V → ℕ) :=
  ∑ e ∈ G, (3*A.k+1)^(d e)

def fork (G : Graph V) (e : Edge V) (d : Edge V → ℕ) (f : Edge V) :=
  if f ∈ G then d f else d e - 1

def demand (A : Palette) (b y : ℝ) (G : Graph V) (d : Edge V → ℕ) :=
  ∏ e ∈ G, A.profile.iter b (d e) / y

def options (A : Palette) (Z : Finset V) (t : ℕ) : Finset (Choice V) :=
  if t = 0 then {(∅,0)} else menu A ∅ Z

variable {Z B : Finset V} {r : Choice V} {e : Edge V} {G : Graph V}
  {d : Edge V → ℕ} {t : ℕ} {b y : ℝ}

theorem option_zero (h : r ∈ options A Z t) (ht : t = 0) : r.1 = ∅ := by
  have H : r = (∅,0) := by simpa [options,ht] using h
  rw [H]

theorem option_expansion [Fintype V] (he : e ∈ G) (hs : Sound G) (hv : pts G ⊆ B)
    (h : r ∈ options A (univ \ B) t) : Expansion A B G e r := by
  by_cases ht : t = 0
  · have H : r = (∅,0) := by simpa [options,ht] using h
    subst r
    exact ⟨he,by simp [Legal,A.seed,hs e he],hv,by simp⟩
  rw [options,if_neg ht,menu,mem_biUnion] at h
  obtain ⟨j,hj,hg⟩ := h
  obtain ⟨⟨hsub,rfl⟩,hc⟩ := mem_groups.mp hg
  have hd : Disjoint B r.1 := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp (mem_sdiff.mp (hsub hb)).1).2 ha
  exact ⟨he,⟨hs e he,hd.mono_left ((pts_edge he).trans hv),(mem_Icc.mp hj).2,hc⟩,hv,hd⟩

namespace Expansion

theorem fork_sum {M : Type} [AddCommMonoid M] (h : Expansion A B G e r)
    (g : ℕ → M) :
    (∑ f ∈ nextG G e r.1, g (fork G e d f)) =
      (∑ f ∈ G.erase e, g (d f)) + (2*r.1.card) • g (d e - 1) := by
  unfold nextG
  rw [sum_union (h.freshLinks.mono_left (erase_subset _ _))]
  congr 1
  · exact sum_congr rfl fun f hf => by rw [fork,if_pos (mem_erase.mp hf).2]
  · rw [sum_congr (g := fun _ => g (d e - 1)) rfl
      (fun f hf => by rw [fork,if_neg (disjoint_right.mp h.freshLinks hf)]),sum_const,
      links_card h.legal.2.1,h.legal.1]

theorem fork_demand (h : Expansion A B G e r) (b y : ℝ) (d : Edge V → ℕ) :
    demand A b y (nextG G e r.1) (fork G e d) =
      demand A b y (G.erase e) d * (A.profile.iter b (d e - 1)/y)^(2*r.1.card) := by
  unfold demand nextG
  rw [prod_union (h.freshLinks.mono_left (erase_subset _ _))]
  congr 1
  · exact prod_congr rfl fun f hf => by rw [fork,if_pos (mem_erase.mp hf).2]
  · rw [prod_congr (g := fun _ => A.profile.iter b (d e - 1) / y) rfl
      (fun f hf => by rw [fork,if_neg (disjoint_right.mp h.freshLinks hf)]),prod_const,
      links_card h.legal.2.1,h.legal.1]

theorem decrease (h : Expansion A B G e r) (hz : d e = 0 → r.1 = ∅) :
    fuel A (nextG G e r.1) (fork G e d) + r.1.card + 1 ≤ fuel A G d := by
  let u := 3*A.k+1
  unfold fuel
  rw [h.fork_sum (d := d) (fun i => u^i),smul_eq_mul,
    ← sum_erase_add G (fun f => (3*A.k+1)^(d f)) h.root]
  change (∑ f ∈ G.erase e, u^(d f)) + _ + _ + 1 ≤ (∑ f ∈ G.erase e, u^(d f)) + u^(d e)
  cases he : d e with
  | zero => simp [hz he]
  | succ t =>
    simp only [Nat.succ_sub_one,pow_succ]
    have ha : 1 ≤ u^t := Nat.one_le_pow t u (by unfold u;omega)
    have hb := h.legal.2.2.1
    have hc := Nat.mul_le_mul_right (u^t) hb
    have hd := Nat.mul_le_mul_left A.k ha
    have hp : u^t*u=u^t*(3*A.k+1) := rfl
    nlinarith

theorem next_pts (h : Expansion A B G e r) : pts (nextG G e r.1) ⊆ B ∪ r.1 := by
  have sub : nextG G e r.1 ⊆ G ∪ links e r.1 := union_subset_union (erase_subset _ _) (Subset.refl _)
  apply (pts_mono sub).trans
  rw [links_pts h.root h.legal.1]
  exact union_subset_union h.vertices (Subset.refl _)

theorem next_sound (h : Expansion A B G e r) (hs : Sound G) : Sound (nextG G e r.1) := by
  intro f hf
  exact spread_sound hs h.legal f
    (union_subset_union (erase_subset e G) (Subset.refl _) hf)

end Expansion

theorem falling_bound (hy : 0 < y) {N j : ℕ} (h : y^2 + j ≤ (N:ℝ)) :
    (y^2)^j ≤ (N.descFactorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,pow_succ',Nat.cast_mul]
    push_cast at h
    have hj : (j:ℝ) ≤ N := by nlinarith
    rw [Nat.cast_sub (by exact_mod_cast hj : j ≤ N)]
    exact mul_le_mul (by linarith : y^2 ≤ (N:ℝ) - j) (ih (by linarith))
      (by positivity) (by linarith)

theorem option_sum (A : Palette) (Z : Finset V) (t : ℕ) (hb : 0 < b) (hy : 0 < y)
    (hZ : y^2 + A.k ≤ (Z.card:ℝ)) :
    A.profile.iter b t / y ≤
      ∑ r ∈ options A Z t, (b/y) * (A.profile.iter b (t-1)/y)^(2*r.1.card) := by
  cases t with
  | zero => simp [options,Profile.iter]
  | succ t =>
    rw [options,if_neg (Nat.succ_ne_zero t),menu,sum_biUnion (groups_disjoint _ _ _),
      Nat.succ_sub_one,Profile.iter,A.F_sum,mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← div_eq_mul_inv]
    let x := A.profile.iter b t
    have hx : 0 < x := A.profile.iter_pos hb t
    have hj' : (j:ℝ) ≤ A.k := by exact_mod_cast (mem_Icc.mp hj).2
    have H := falling_bound (j := j) (N := Z.card) hy (by linarith)
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at H
    have hjp : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hh : (1:ℝ) / j.factorial ≤ (Z.card.choose j : ℝ) / y^(2*j) := by
      rw [div_le_div_iff₀ hjp (by positivity),one_mul,mul_comm _ (j.factorial:ℝ),pow_mul]
      exact H
    have eq : (∑ r ∈ groups A ∅ Z j, (b/y)*(x/y)^(2*r.1.card)) =
        (Z.card.choose j : ℝ) * A.colours j * ((b/y)*(x/y)^(2*j)) := by
      rw [sum_congr (g := fun _ => (b/y)*(x/y)^(2*j)) rfl
        (fun r hr => by rw [(mem_groups.mp hr).1.2]),sum_const,groups,card_product,
        card_powersetCard,sdiff_empty,card_range,nsmul_eq_mul,Nat.cast_mul]
    change b * (_ * x^(2*j)) / y ≤ ∑ r ∈ groups A ∅ Z j, (b/y)*(x/y)^(2*r.1.card)
    rw [eq, div_pow]
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ b/y*(A.colours j:ℝ)*x^(2*j) by positivity)
    convert hh' using 1 <;> ring

theorem demand_step [Fintype V] {e : Edge V} {G : Graph V} (he : e ∈ G) (hs : Sound G)
    (hv : pts G ⊆ B) (hb : 0 < b) (hy : 0 < y)
    (hZ : y^2 + A.k ≤ ((univ \ B).card:ℝ)) :
    demand A b y G d ≤
      ∑ r ∈ options A (univ \ B) (d e),
        b/y * demand A b y (nextG G e r.1) (fork G e d) := by
  have pos : 0 ≤ demand A b y (G.erase e) d :=
    prod_nonneg fun _ _ => div_nonneg (A.profile.iter_pos hb _).le hy.le
  rw [show demand A b y G d = demand A b y (G.erase e) d *
      (A.profile.iter b (d e)/y) from (prod_erase_mul G _ he).symm]
  apply le_trans (mul_le_mul_of_nonneg_left (option_sum A _ _ hb hy hZ) pos)
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [(option_expansion he hs hv hr).fork_demand]
  exact le_of_eq (by ring)

end Triadic
