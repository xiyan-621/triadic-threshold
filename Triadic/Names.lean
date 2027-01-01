import Triadic.PatternTest

/-!
# Finite sets of names and injective labellings

The names are natural numbers. A labelling is extended by a fixed value
outside the finite domain. This lets us adjoin new free names without
changing the type of any product or statistic.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Names
abbrev Map (V : Type) := ℕ → V
abbrev SetOf := Finset ℕ
abbrev Edges := Graph ℕ
variable {V W : Type} [Fintype V] [Nonempty V] {A R U : SetOf} {B : Edges}
  {x y ρ : Map V}

def extend (A : SetOf) (g : A → V) : Map V := fun i =>
  if h : i ∈ A then g ⟨i,h⟩ else Classical.arbitrary V

def assignments (V : Type) [Fintype V] [Nonempty V] (A : SetOf) :=
  (univ : Finset (A → V)).image (extend A)

def restrict (A : SetOf) (x : Map V) : Map V := extend A (fun i => x i.val)

def inj (V : Type) [Fintype V] [Nonempty V] (A : SetOf) :=
  (assignments V A).filter fun x => Set.InjOn x A

def pinned (A R : SetOf) (ρ : Map V) :=
  (inj V A).filter fun x => ∀ i ∈ R, x i = ρ i

def edge (x : Map V) (e : Edge ℕ) : Edge V := e.image x

omit [Fintype V] in
@[simp] theorem restrict_in {i : ℕ} (hi : i ∈ A) : restrict A x i = x i := by
  simp [restrict,extend,hi]

omit [Fintype V] in
@[simp] theorem restrict_out {i : ℕ} (hi : i ∉ A) :
    restrict A x i = Classical.arbitrary V := by simp [restrict,extend,hi]

theorem restrict_mem (x : Map V) (A : SetOf) : restrict A x ∈ assignments V A :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem assignment_iff : x ∈ assignments V A ↔ ∀ i ∉ A, x i = Classical.arbitrary V := by
  constructor
  · intro hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact fun i hi => dif_neg hi
  intro hx
  have ht : restrict A x = x := by
    funext i
    by_cases hi : i ∈ A
    · exact restrict_in hi
    · exact (restrict_out hi).trans (hx i hi).symm
  rw [← ht]
  exact restrict_mem _ _

theorem assign_ext (hx : x ∈ assignments V A) (hy : y ∈ assignments V A)
    (h : ∀ i ∈ A, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ A
  · exact h _ hi
  exact (assignment_iff.mp hx i hi).trans (assignment_iff.mp hy i hi).symm

theorem size_le (V : Type) [Fintype V] [Nonempty V] (A : SetOf) :
    (assignments V A).card ≤ Fintype.card V ^ A.card := by
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_coe])

theorem inj_iff : x ∈ inj V A ↔ x ∈ assignments V A ∧ Set.InjOn x A := mem_filter
theorem pinned_iff : x ∈ pinned A R ρ ↔ x ∈ inj V A ∧ ∀ i ∈ R, x i = ρ i := mem_filter

theorem inj_restrict (hx : x ∈ inj V A) (h : U ⊆ A) : restrict U x ∈ inj V U := by
  refine inj_iff.mpr ⟨restrict_mem _ _,?_⟩
  intro i hi j hj he
  rw [restrict_in hi,restrict_in hj] at he
  exact (inj_iff.mp hx).2 (h hi) (h hj) he

omit [Fintype V] [Nonempty V] in
theorem edge_congr {e : Edge ℕ} (h : ∀ i ∈ e, x i = y i) : edge x e = edge y e :=
  image_congr h

omit [Fintype V] [Nonempty V] in
theorem edge_image (x : Map V) (i j : ℕ) : edge x {i,j} = {x i,x j} := by simp [edge]

omit [Fintype V] [Nonempty V] in
theorem edge_inj {e f : Edge ℕ} (h : Set.InjOn x A) (he : e ⊆ A) (hf : f ⊆ A)
    (heq : edge x e = edge x f) : e = f := by
  apply coe_injective
  apply (h.image_eq_image_iff (coe_subset.mpr he) (coe_subset.mpr hf)).mp
  rw [← coe_image,← coe_image]
  exact congrArg (fun s : Edge V => (↑s : Set V)) heq

/-- A choice of free endpoints accepting at most two edges each. The set
D allows some arcs to be left uncharged when extra roots are fixed. -/
structure Orientation (A : SetOf) (B D : Edges) (w : Edge ℕ → ℕ) : Prop where
  sub : D ⊆ B
  atFree : ∀ e ∈ D, w e ∈ A
  endpoint : ∀ e ∈ D, w e ∈ e
  cap : ∀ a ∈ A, Corners.freq D w a ≤ 2

end Triadic.Names
