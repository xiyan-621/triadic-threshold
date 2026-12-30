import Triadic.Geometry

/-! A subprobability distribution for one step of a reverse exploration. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type}

theorem esymm_factorial (S : Finset V) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (j : ℕ) :
    (j.factorial : ℝ) * (∑ W ∈ S.powersetCard j, ∏ v ∈ W, p v) ≤ (∑ v ∈ S, p v)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let L := (S.powersetCard (j+1)).sigma fun W => W
    let R := S ×ˢ S.powersetCard j
    let φ : (Σ _ : Finset V, V) → V × Finset V := fun a => (a.2,a.1.erase a.2)
    let cost := fun a : V × Finset V => p a.1 * ∏ v ∈ a.2, p v
    have hinj : Set.InjOn φ (↑L) := by
      rintro ⟨s,x⟩ hx ⟨t,y⟩ hy eq
      change (x,s.erase x) = (y,t.erase y) at eq
      obtain ⟨rfl,he⟩ := Prod.mk.inj eq
      have h : s = t := by
        have ex := congrArg (insert x) he
        rwa [insert_erase (mem_sigma.mp hx).2,insert_erase (mem_sigma.mp hy).2] at ex
      subst t
      rfl
    have hsub : L.image φ ⊆ R := by
      intro a ha
      obtain ⟨⟨W,x⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hs,hx⟩ := mem_sigma.mp h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
      exact mem_product.mpr ⟨hs hx,mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hs, by simp only [φ,card_erase_of_mem hx,hc,Nat.add_sub_cancel]⟩⟩
    have hE : ∑ a ∈ L.image φ, cost a =
        ((j:ℝ)+1) * ∑ W ∈ S.powersetCard (j+1), ∏ v ∈ W, p v := by
      rw [sum_image hinj]
      unfold L
      rw [sum_sigma,mul_sum]
      refine sum_congr rfl fun W hw => ?_
      have hc := (mem_powersetCard.mp hw).2
      calc
        _ = ∑ _x ∈ W, ∏ v ∈ W, p v := sum_congr rfl fun x hx => mul_prod_erase W p hx
        _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; push_cast; rfl
    have hh : ∑ a ∈ L.image φ, cost a ≤ ∑ a ∈ R, cost a :=
      sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
        mul_nonneg (hp _) (prod_nonneg fun v _ => hp v)
    rw [hE] at hh
    have heR : ∑ a ∈ R, cost a = (∑ x ∈ S, p x) * (∑ W ∈ S.powersetCard j, ∏ v ∈ W, p v) := by
      simp only [R,cost,sum_product,← mul_sum,← sum_mul]
    rw [heR] at hh
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) j.factorial)
    have h2 := mul_le_mul_of_nonneg_right ih (sum_nonneg (s := S) (fun i _ => hp i))
    linarith only [h1,h2]

def price (n : ℕ) (z τ : ℝ) (G : Graph V) (v : V) :=
  if v ∈ pts G then τ else z^2 / n

def stepMass (n : ℕ) (b z τ : ℝ) (G : Graph V) (r : Choice V) : ℝ :=
  b / z * ∏ v ∈ r.1, price n z τ G v

theorem price_nonneg {τ : ℝ} (ht : 0 ≤ τ) (n : ℕ) (z : ℝ) (G : Graph V) (v : V) :
    0 ≤ price n z τ G v := by unfold price; split <;> positivity

theorem stepMass_nonneg {b z τ : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) (ht : 0 ≤ τ)
    (n : ℕ) (G : Graph V) (r : Choice V) :
    0 ≤ stepMass n b z τ G r :=
  mul_nonneg (div_nonneg hb hz) (prod_nonneg fun v _ => price_nonneg ht _ _ _ v)

theorem stepMass_split (b z τ : ℝ) (n : ℕ) (G : Graph V) (r : Choice V) :
    stepMass n b z τ G r =
    b / z * (τ ^ (r.1 ∩ pts G).card * (z^2/n) ^ (r.1 \ pts G).card) := by
  have h : (r.1.filter fun x => x ∉ pts G) = r.1 \ pts G := by ext; simp
  unfold stepMass price
  rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,h]

theorem mass_le_one [Fintype V] {A : Palette} {b z τ x : ℝ} {n : ℕ}
    (G : Graph V) (e : Edge V) (hn : 0 < n) (hv : Fintype.card V ≤ n)
    (hb : 0 ≤ b) (hz : 0 < z) (ht : 0 ≤ τ)
    (budget : (pts G).card * τ + z^2 ≤ x^2) (hgap : b * A.profile.F x ≤ z) :
    (∑ r ∈ menu A e univ, stepMass n b z τ G r) ≤ 1 := by
  let p := price n z τ G
  have hp : ∀ v, 0 ≤ p v := price_nonneg ht _ _ _
  have hP : (∑ v ∈ univ \ e, p v) ≤ x^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hp i) ?_
    refine le_trans ?_ budget
    unfold p price
    rw [sum_ite, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
    apply add_le_add le_rfl
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc,div_le_iff₀ hn', mul_comm (z^2)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (card_le_univ _).trans hv
  calc
    _ ≤ b / z * A.profile.F x := by
      rw [A.F_sum,menu,sum_biUnion (groups_disjoint A e univ),mul_sum]
      apply sum_le_sum
      intro j _
      have hpow := (esymm_factorial (univ \ e) p hp j).trans
        (pow_le_pow_left₀ (sum_nonneg (fun i _ => hp i)) hP j)
      have hj : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      let R := ∑ W ∈ (univ \ e).powersetCard j, ∏ v ∈ W, p v
      have hh : R ≤ (x^2)^j / j.factorial := (le_div_iff₀' hj).mpr hpow
      rw [groups,sum_product]
      simp only [stepMass,sum_const,card_range,nsmul_eq_mul,← mul_sum]
      rw [pow_mul]
      have := mul_le_mul_of_nonneg_left hh
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.colours j)) (div_nonneg hb hz.le))
      unfold R p at this
      convert this using 1 <;> ring
    _ ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ hz,one_mul]; exact hgap

end Triadic
