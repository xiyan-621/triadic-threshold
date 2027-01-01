import Triadic.InsertError

/-! # The first-order replacement rule for mixed densities -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names
variable {A R : SetOf} {B : Edges} {u v k : ℕ} {t : Bool} {f : Edge ℕ}

theorem Replacement.chord (H : Replacement A R B u v k t)
    (ho : OpenEdge R (without B u v) f) : Tame R ({f} ∪ without B u v) := by
  rcases H.basic.ok.cover with hr | hs
  · exact .inl hr
  obtain ⟨a,ha,hh⟩ := ho.2
  rw [show {f} ∪ without B u v = insert f (without B u v) by ext;simp]
  exact .inr (hs.add ha hh)

namespace Tower
variable (s : Tower)

def oldFactor (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  s.c i * (3/2 + (s.common i j (x u) (x v) + s.remaining A u v i j x)/2)

theorem old_eq {i : ℕ} {ρ x : Map (s.V i)} (hx : x ∈ pinned A R ρ)
    (hu : u ∈ A) (hv : v ∈ A) (j : ℕ → ℕ) :
    s.oldPart A u v i (j i) x =
      ∑ a ∈ A \ {u,v}, strip (s.edges j) u v a i x * s.oldFactor A u v i (j i) x := by
  rw [← sum_mul,oldPart,offers,oldFactor,s.remaining_eq hx hu hv]
  unfold strip edges bookCount
  ring

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {m : Ink s} {d : ℤ}

theorem old_rate (hs : l.Readable J) (H : Replacement A R B u v k t)
    (hj : l.Below j J) :
    l.Weight J A ∅ 0 (fun i => s.oldFactor A u v i (j i)) := by
  have p := H.basic
  refine Weight.scalar ?_ ?_
  · intro i x y he
    have he' : unused A x = unused A y := by
      ext z
      rw [mem_unused,mem_unused]
      exact forall_congr' fun a => forall_congr' fun ha => by rw [he _ ha]
    unfold Tower.oldFactor Tower.remaining
    rw [he _ p.cu,he _ p.cv,he']
  intro x hx
  have hxy := inj_ne hx p.cu p.cv p.diff
  have h₁ := hs.common_rate (x := fun i => x i u) (y := fun i => x i v) hj hxy
  have h₂ := hs.remaining_rate (ξ := x) hj hxy A
  exact l.rateC.soft.mulR ((Rate.const (3/2)).add ((h₁.add h₂).div 2))

theorem pair_old (hs : l.Readable J) (hk : 0 < k) (H : Replacement A R B u v k t)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true (-4) A R ρ (words (without B u v) m)
      (fun i => s.oldPart A u v i (j i)) := by
  have p := H.basic
  have hf := old_rate hs H hj
  let F := fun i (x : Map (s.V i)) a => strip (s.edges j) u v a i x * s.oldFactor A u v i (j i) x
  have hh (a) (ha : a ∈ A \ {u,v}) :
      l.Pairing true (-4) A R ρ (words (without B u v) m) (fun i x => F i x a) := by
    obtain ⟨f,hfu,hf'⟩ := H.open_pages hk a (mem_sdiff.mp ha).2
    have h₁ := ((hs.majorB hj).strip_mark p.cu p.cv (mem_sdiff.mp ha).1 hfu).times hf
    have h₂ : pts {f} ⊆ A := by
      rw [show pts {f} = f by ext;simp]
      exact (pts_edge hfu).trans (page_in p.cu p.cv (mem_sdiff.mp ha).1)
    have h₃ := integral_basic hs H.roots Subset.rfl h₂ p.dom
      (disjoint_singleton_left.mpr hf'.1) (H.chord hf') h₁ (hm.major hs) ρ
    exact h₃.of_eq (Eventually.of_forall fun i => mass_congr fun x _ => mul_comm _ _)
  exact (Pairing.sum (F := F) hh).congr
    (Eventually.of_forall fun _ _ hx => s.old_eq hx p.cu p.cv j)

theorem rough_insert (hs : l.Readable J) (hk : 0 < k) (H : Replacement A R B u v k t)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-4) A R ρ (words (without B u v) m) (fun i x =>
      s.rawGap A u v i (j i) x - s.bias i (j i)) := by
  have h₁ := (pair_rest hs H hm hj ρ).up (by decide : (-8:ℤ) ≤ -4)
  exact ((h₁.add (pair_quadratic hs H hm hj ρ)).add (pair_old hs hk H hm hj.prev ρ)).congr
    (Eventually.of_forall fun _ _ _ => by simp only [sub_add_cancel])

end Cut
end Triadic.Fine
