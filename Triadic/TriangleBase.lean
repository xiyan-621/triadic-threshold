import Triadic.PageMeans

/-! # Single-edge backgrounds for the triangle calculation -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem ForkAt.last {A : SetOf} {u v a : ℕ} (p : ForkAt A u v a) :
    LastPage A {{u,v}} u v a := by
  have h : pts ({{u,v}} : Edges) = {u,v} := by ext;simp
  refine ⟨?_,p.geometry.1.weaken.sub (singleton_subset_iff.mpr (mem_insert_self _ _)),
    mem_singleton_self _,p.ca,?_⟩
  · rw [h];exact pair_in p.cu p.cv
  rw [h];exact (mem_sdiff.mp p.old).2

theorem ForkAt.rotate {A : SetOf} {u v a : ℕ} (p : ForkAt A u v a) :
    ForkAt A a u v := ⟨p.ca,p.cu,p.cv,p.ua.symm,p.va.symm,p.uv⟩

def triangleMean {s : Tower} (A : SetOf) (u v a : ℕ) (ρ : Pins s) (K M N : Kernel s) :=
  pageMean A {{u,v}} u v a ρ (solid K) M N

theorem triangle_turn {s : Tower} (A : SetOf) (u v a : ℕ) (ρ : Pins s) (K M N : Kernel s) :
    triangleMean A u v a ρ K M N = triangleMean A u a v ρ M K N := by
  funext i
  apply mass_congr
  intro x _
  simp only [words,word,solid,prod_singleton]
  rw [pair_comm a v,mul_comm (K _ _)]

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem Dated.single (h : l.Dated J ε K) (e : Edge ℕ) :
    l.Raw J {e} (solid K) := fun _ _ => h.raw (fun _ => rfl)

theorem edge_average (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (he : ∀ i, m i {u,v} = s.B i (j i)) (ρ : Pins s) :
    l.Near ε (value A ∅ {{u,v}} ρ m) two.root := by
  have hm : l.Raw J {{u,v}} m := by
    intro e h'
    rw [mem_singleton.mp h']
    exact .inr ⟨j,hj.le,Eventually.of_forall he⟩
  apply Near.change (a := two.root*1) _ (mul_one _)
  refine h.reduce p.last.hb p.last.ok hm (mem_singleton_self _) p.swap.atom hj
    (Eventually.of_forall he) ?_
  rw [erase_singleton]
  exact hj.near.prec.mass_empty A ρ m

theorem edge_centre (h : l.Regular J) (p : ForkAt A u v a) (hk : l.SignedAt J ε K)
    (ρ : Pins s) :
    l.Near ε (value A ∅ {{u,v}} ρ (solid K)) 0 := by
  have hh := h.loose p.last.hb p.last.ok (hk.dated.single _) (mem_singleton_self _)
    p.swap.atom (hk.centre (fun _ => rfl)) ρ
  obtain ⟨k,hk,_⟩ := hk
  exact hk.near.prec.tiny hh (by decide)

theorem single_spine (h : l.Regular J) (p : ForkAt A u v a) (hk : l.Dated J ε K)
    (ρ : Pins s) :
    l.SpineValue J ε A {{u,v}} u v ρ (solid K) two.root :=
  ⟨hk,fun _ ht => edge_average h p ht (fun _ => if_pos (mem_singleton_self _)) ρ⟩

theorem tri_ZZZ (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) {q : ℕ → ℕ} (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.innov j) (s.innov k) (s.innov q)) 0 :=
  page_ZZ h p.last (fun _ _ => ⟨j,hj.le,Eventually.of_forall fun _ => rfl⟩) hk hq ρ

theorem tri_ZXZ (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) {q : ℕ → ℕ} (hq : l.Timed J ε q) (ρ : Pins s) :
    l.Near ε (triangleMean A u v a ρ (s.innov j) (s.centered k) (s.innov q)) (two.root/2) :=
  (page_X h p.last (hj.Z.dated.single _) (single_spine h p hj.Z.dated ρ)
    hk hq.Z.dated (tri_ZZZ h p hj hk hq ρ)).change (zero_add _)

end Cut
end Triadic.Fine
