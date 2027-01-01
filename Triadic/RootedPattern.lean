import Triadic.Names

/-! # Allowing arbitrary prescribed vertices and observation times -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]
  {A R : SetOf} {B D : Edges} {w : Edge ℕ → ℕ} {l L t : ℝ}

def PinnedLab (A R : SetOf) (ρ : Map V) (x : pinned A R ρ) : Map V := x.val
def PinnedEdge (A R : SetOf) (ρ : Map V) (x : pinned A R ρ) := edge x.val

theorem pinned_record (A R : SetOf) (ρ : Map V) :
    Corners.encoded (A \ R) (PinnedLab A R ρ) := by
  intro x y he
  obtain ⟨hx,hx'⟩ := pinned_iff.mp x.2
  obtain ⟨hy,hy'⟩ := pinned_iff.mp y.2
  refine Subtype.ext (assign_ext (inj_iff.mp hx).1 (inj_iff.mp hy).1 ?_)
  intro i hi
  by_cases h : i ∈ R
  · exact (hx' _ h).trans (hy' _ h).symm
  exact he i (mem_sdiff.mpr ⟨hi,h⟩)

theorem pinned_incident (ρ : Map V) (hb : pts B ⊆ A) {a : ℕ} {b : Edge ℕ}
    (ha : a ∈ A \ R) (hab : a ∈ b) :
    Corners.Carries (A \ R) B (PinnedLab A R ρ) (PinnedEdge A R ρ) a b := by
  intro x y c hc he
  obtain ⟨hx,hx'⟩ := pinned_iff.mp x.2
  obtain ⟨hy,hy'⟩ := pinned_iff.mp y.2
  obtain ⟨ha₁,ha₂⟩ := mem_sdiff.mp ha
  unfold PinnedEdge at he
  have hv : x.1 a ∈ edge y.1 c := he ▸ (mem_image_of_mem x.1 hab : x.1 a ∈ edge x.1 b)
  obtain ⟨u,hu,eq⟩ := mem_image.mp hv
  have hu' := hb (pts_edge hc hu)
  have hn : u ∉ R := by
    intro h
    have heq : x.1 u = x.1 a := (hx' _ h).trans ((hy' _ h).symm.trans eq)
    exact ha₂ ((inj_iff.mp hx).2 hu' ha₁ heq ▸ h)
  exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu',hn⟩,eq⟩

theorem pinned_pattern (ρ : Map V) (hb : pts B ⊆ A) (ha : A \ R ⊆ pts B)
    (ho : Orientation (A \ R) B D w) :
    Corners.Pattern (A \ R) B D (PinnedLab A R ρ) (PinnedEdge A R ρ) w := by
  refine ⟨pinned_record A R ρ,?_,?_,ho.sub,ho.atFree,?_,ho.cap⟩
  · intro x e he f hf
    exact edge_inj (inj_iff.mp (pinned_iff.mp x.2).1).2
      ((pts_edge he).trans hb) ((pts_edge hf).trans hb)
  · intro i hi
    obtain ⟨e,he,hie⟩ := mem_pts.mp (ha hi)
    exact ⟨e,he,pinned_incident ρ hb hi hie⟩
  · exact fun e he => pinned_incident ρ hb (ho.atFree e he) (ho.endpoint e he)

def slot (B : Edges) (e : Edge ℕ) : Option B :=
  if h : e ∈ B then some ⟨e,h⟩ else none

def raw (A R : SetOf) (B : Edges) (ρ : Map V) (τ : Edge ℕ → ℕ) (X : Tape V) : ℝ :=
  ∑ x ∈ pinned A R ρ, ∏ e ∈ B, X (edge x e) (τ e)

def schedule (B : Edges) (τ : Edge ℕ → ℕ) : Option B → ℕ
  | some e => τ e.val
  | none => 0

theorem raw_eq (A R : SetOf) (B : Edges) (ρ : Map V) (τ : Edge ℕ → ℕ) (X : Tape V) :
    raw A R B ρ τ X = Corners.poly B (PinnedEdge A R ρ) (slot B)
      (Corners.table (schedule B τ) X) := by
  unfold raw Corners.poly
  rw [← sum_coe_sort]
  refine sum_congr rfl fun x _ => prod_congr rfl fun e he => ?_
  simp only [Corners.table,slot,dif_pos he,schedule,PinnedEdge]

theorem fixed_pattern (hb : pts B ⊆ A) (ha : A \ R ⊆ pts B)
    (ho : Orientation (A \ R) B D w) (ht : 1 ≤ t) (hn : (Fintype.card V:ℝ) ≤ t^4)
    (hl : 0 < l) (hl' : l ≤ 1) (hL : 1 ≤ L) (hlL : l*t^2 ≤ L) (k r : ℕ)
    (ρ : Map V) (τ : Edge ℕ → ℕ) :
    Certified l (Corners.price L t (A \ R).card B.card (B.card+1) k r)
      (fun X => Corners.margin t k (A \ R).card D.card (raw A R B ρ τ X)) := by
  have hh := Corners.price_bound (slot B) (schedule B τ) (pinned_pattern ρ hb ha ho)
    ht hn hl hl' hL hlL k r
  simp only [Fintype.card_option,Fintype.card_coe] at hh
  simp_rw [raw_eq]
  exact hh

end Triadic.Names
