import Triadic.WingReduction

/-! # A page whose middle vertex has no further incidences -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

structure LastPage (A : SetOf) (B : Edges) (u v a : ℕ) : Prop where
  hb : pts B ⊆ A
  ok : Class ∅ B 2
  spine : ({u,v} : Edge ℕ) ∈ B
  ha : a ∈ A
  free : a ∉ pts B

namespace LastPage
variable {A : SetOf} {B : Edges} {u v a : ℕ} (p : LastPage A B u v a)
include p

theorem flip : LastPage A B v u a :=
  ⟨p.hb,p.ok,by rw [pair_comm];exact p.spine,p.ha,p.free⟩

theorem forked : ForkAt A u v a := by
  have hu := left_pt p.spine
  have hv := right_pt p.spine
  exact ⟨p.hb hu,p.hb hv,p.ha,distinct p.ok.sound p.spine,touch hu p.free,touch hv p.free⟩

theorem whole : Class ∅ (B ∪ page u v a) 2 :=
  p.ok.push p.free (not_mem_empty _) p.forked.uv p.forked.ua p.forked.va (.inl (not_mem_empty _))

theorem whole_dom : pts (B ∪ page u v a) ⊆ A := by
  rw [on_union]
  exact union_subset p.hb (page_in p.forked.cu p.forked.cv p.ha)

theorem clear : ({a,v} : Edge ℕ) ∉ B := fun h => p.free (left_pt h)

theorem arm (w : ℕ) (h : ({a,w} : Edge ℕ) ∈ insert {a,v} B) : w = v := by
  have he := (mem_insert.mp h).resolve_right fun he => p.free (left_pt he)
  have := endpoints_cases he
  omega

theorem wing : Wing A (insert {a,v} B) u a v := by
  have q := p.forked
  have hsub : insert ({a,v} : Edge ℕ) B ⊆ B ∪ page u v a :=
    insert_subset (mem_union_right _ (by rw [pair_comm];simp [page])) subset_union_left
  have hc := p.whole.sub hsub
  have hn : ({u,a} : Edge ℕ) ∉ insert {a,v} B := by
    intro he
    rw [pair_comm u a] at he
    exact q.uv (p.arm _ he)
  refine ⟨⟨empty_subset _,(pts_mono hsub).trans p.whole_dom,q.cu,q.ca,q.ua,hn,
    .inl (not_mem_empty _),hc⟩,q.cv,q.uv,q.va.symm,mem_insert_of_mem p.spine,
    mem_insert_self _ _,fun w _ hw h => hw (p.arm w h),?_⟩
  apply loose_pair
  intro w hw
  rw [p.arm w hw]
  exact fun he => distinct hc.sound he rfl

end LastPage

def pageMean {s : Tower} (A : SetOf) (B : Edges) (u v a : ℕ) (ρ : Pins s) (m : Ink s)
    (K M : Kernel s) : ℕ → ℝ := avgPins A ∅ ρ (fun i x =>
  words B m i x * K i (edge x {u,a}) * M i (edge x {v,a}))

theorem pageMean_flip {s : Tower} (A : SetOf) (B : Edges) (u v a : ℕ) (ρ : Pins s) (m : Ink s)
    (K M : Kernel s) :
    pageMean A B u v a ρ m K M = pageMean A B v u a ρ m M K := by
  funext i
  exact mass_congr fun _ _ => mul_right_comm _ _ _

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem Raw.mark (h : l.Raw J B m) (hk : l.Dated J ε K) (e : Edge ℕ) :
    l.Raw J (insert e B) (writeOn m {e} K) := by
  intro f hf
  by_cases he : f = e
  · subst f
    exact hk.raw fun _ => if_pos (mem_singleton_self _)
  have hh : f ∉ ({e} : Edges) := by simpa using he
  rcases h f ((mem_insert.mp hf).resolve_left he) with h'|⟨k,hk,hk'⟩
  · exact .inl (h'.away hh _)
  exact .inr ⟨k,hk,hk'.mono fun _ hi => (if_neg hh).trans hi⟩

end Cut
end Triadic.Fine
