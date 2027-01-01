import Triadic.RowBound

/-! # An isolated centred edge costs N⁻¹ in an injective density -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R : SetOf} {B D : Edges}
  {u v : ℕ} {m : Ink s}

theorem absolute_word (hs : l.Readable J) (hr : R ⊆ A) (hb : pts B ⊆ A)
    (ht : Tame R B) (hm : l.MajorOn J B m) (ρ : Pins s) :
    l.O 0 (avgPins A R ρ (fun i x => |word B (m i) x|)) :=
  (Weight.word hb hm).absolute hs hr Subset.rfl hb ht ρ

theorem independent_pair (hs : l.Readable J) (hr : R ⊆ A) (hd : pts D ⊆ A)
    (ht : Tame R D) (hm : l.MajorOn J D m) (hu : u ∉ A) (hv : v ∉ insert u A)
    (hx : l.ObservedX J m {u,v}) (ρ : Pins s) :
    l.O (-8) (value (insert v (insert u A)) R (insert {u,v} D) ρ m) := by
  obtain ⟨j,hj,hx⟩ := hx
  have he : ({u,v} : Edge ℕ) ∉ D := fun h => hu (hd (left_pt h))
  have hp := mass_rate (F := fun i x => distinctPair (s.X i (j i)) (unused A x))
    (G := fun i => word D (m i)) (fun x hx => hs.pairX hj hx) (absolute_word hs hr hd ht hm ρ)
  apply hp.of_eq
  filter_upwards [hx] with i hi
  have hh := pair_condition (ρ := ρ i) hr hu hv (word_local hd (m i)) (s.X i (j i))
  refine Eq.trans ?_ (hh.trans ?_)
  · unfold value density
    refine mass_congr fun x _ => ?_
    rw [word,prod_insert he,hi,edge_duo,mul_comm];rfl
  exact mass_congr fun _ _ => mul_comm _ _

theorem isolated_X (hs : l.Readable J) (hr : R ⊆ A) (hb : pts B ⊆ A) (ht : Tame R B)
    (hm : l.MajorOn J B m) (he : ({u,v} : Edge ℕ) ∈ B) (huv : u ≠ v)
    (hu : ¬ Held R (B.erase {u,v}) u) (hv : ¬ Held R (B.erase {u,v}) v)
    (hx : l.ObservedX J m {u,v}) (ρ : Pins s) : l.O (-8) (value A R B ρ m) := by
  let D := B.erase {u,v}
  let Q := (A.erase v).erase u
  have hu' : u ∉ R ∧ u ∉ pts D := not_or.mp hu
  have hv' : v ∉ R ∧ v ∉ pts D := not_or.mp hv
  have hr' : R ⊆ Q := subset_erase.mpr ⟨subset_erase.mpr ⟨hr,hv'.1⟩,hu'.1⟩
  have hd : pts D ⊆ Q := subset_erase.mpr ⟨subset_erase.mpr
    ⟨(pts_mono (erase_subset _ _)).trans hb,hv'.2⟩,hu'.2⟩
  have hD : l.MajorOn J D m := hm.mono fun _ hi _ h => hi _ (mem_erase.mp h).2
  have huA := mem_erase.mpr ⟨huv,hb (left_pt he)⟩
  have hh := independent_pair hs hr' hd (ht.sub (erase_subset _ _)) hD
    (not_mem_erase _ _) (v := v) (by unfold Q;rw [insert_erase huA];simp) hx ρ
  unfold Q D at hh
  rwa [insert_erase he,insert_erase huA,insert_erase (hb (right_pt he))] at hh

end Triadic.Fine.Cut
