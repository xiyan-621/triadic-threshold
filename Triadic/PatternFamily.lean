import Triadic.RootedPattern

/-! # One test covering every choice of labels and rounds -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]
  {A R : SetOf} {B D : Edges} {w : Edge ℕ → ℕ} {l L t : ℝ}

def clock (B : Edges) (q : ℕ) (σ : B → Fin (q+1)) (e : Edge ℕ) :=
  if h : e ∈ B then (σ ⟨e,h⟩).val else 0

theorem raw_congr (A R : SetOf) (B : Edges) {ρ ρ' : Map V} {τ σ : Edge ℕ → ℕ}
    (hr : ∀ i ∈ R, ρ i = ρ' i) (hc : ∀ e ∈ B, τ e = σ e) (X : Tape V) :
    raw A R B ρ τ X = raw A R B ρ' σ X := by
  have h : pinned A R ρ = pinned A R ρ' := by
    ext x
    rw [pinned_iff,pinned_iff]
    exact and_congr_right fun _ =>
      ⟨fun hp i hi => (hp i hi).trans (hr i hi),fun hp i hi => (hp i hi).trans (hr i hi).symm⟩
  unfold raw
  rw [h]
  exact sum_congr rfl fun x _ => prod_congr rfl fun e he => by rw [hc e he]

/-- Uniform signed estimate in terms of the unscaled innovation. -/
def Accurate (A R : SetOf) (B : Edges) (d q k : ℕ) (t : ℝ) (X : Tape V) :=
  ∀ (ρ : Map V) (τ : Edge ℕ → ℕ), (∀ e ∈ B, τ e ≤ q) →
    Corners.margin t k (A \ R).card d (raw A R B ρ τ X)

def familyCost (N q : ℕ) (A R : SetOf) (B : Edges) (k r : ℕ) (L t : ℝ) :=
  (N:ℝ)^R.card * (q+1:ℝ)^B.card *
    Corners.price L t (A \ R).card B.card (B.card+1) k r

theorem all_choices (hb : pts B ⊆ A) (ha : A \ R ⊆ pts B)
    (ho : Orientation (A \ R) B D w) (ht : 1 ≤ t) (hn : (Fintype.card V:ℝ) ≤ t^4)
    (hl : 0 < l) (hl' : l ≤ 1) (hL : 1 ≤ L) (hlL : l*t^2 ≤ L) (q k r : ℕ) :
    Certified (V := V) l (familyCost (Fintype.card V) q A R B k r L t)
      (Accurate A R B D.card q k t) := by
  let U := (assignments V R) ×ˢ (univ : Finset (B → Fin (q+1)))
  let F := fun a : Map V × (B → Fin (q+1)) => fun X : Tape V =>
    Corners.margin t k (A \ R).card D.card (raw A R B a.1 (clock B q a.2) X)
  have hh := Certified.all U F (fun i _ => fixed_pattern hb ha ho ht hn hl hl' hL hlL
    k r i.1 (clock B q i.2))
  refine hh.mono ?_ ?_
  · unfold familyCost
    apply mul_le_mul_of_nonneg_right
    · unfold U
      rw [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size_le V R) (by positivity)
    · have ht0 := one_pos.trans_le ht
      have hL0 := one_pos.trans_le hL
      unfold Corners.price Corners.labCost
      dsimp only
      positivity
  intro X _ hx ρ τ hτ
  let σ : B → Fin (q+1) := fun e => ⟨τ e.1,Nat.lt_succ_of_le (hτ _ e.2)⟩
  have hr : ∀ i ∈ R, ρ i = restrict R ρ i := fun _ hi => (restrict_in hi).symm
  have ha : ∀ e ∈ B, τ e = clock B q σ e := by
    intro e he
    simp only [clock,dif_pos he,σ]
  rw [raw_congr A R B hr ha]
  exact hx (restrict R ρ,σ) (mem_product.mpr ⟨restrict_mem _ _,mem_univ _⟩)

end Triadic.Names
