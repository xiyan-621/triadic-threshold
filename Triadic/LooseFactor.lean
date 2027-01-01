import Triadic.FlatBase

/-! # Factoring out uncentred edges that occur in no triangle -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem Raw.shift (h : l.Raw J B m) (hj : l.Below j J) (e : Edge ℕ) :
    l.Raw J B (writeOn m {e} (s.centered j)) := by
  intro f hf
  by_cases he : f = e
  · subst f
    exact .inl (.inr ⟨j,hj,Eventually.of_forall fun _ => if_pos (mem_singleton_self _)⟩)
  have h' : f ∉ ({e} : Edges) := by simpa using he
  rcases h f hf with h'₀|⟨k,hk,hh⟩
  · exact .inl (h'₀.away h' _)
  exact .inr ⟨k,hk,hh.mono fun i hi => (if_neg h').trans hi⟩

theorem Raw.rate (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A) (ρ : Pins s) :
    l.O 0 (value A ∅ B ρ m) := by
  apply Rate.of_eq (h.pair hs hb (ρ := ρ) (φ := fun _ _ => 1)
    (fun _ _ => Rate.const _))
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => (mul_one _).symm

theorem Regular.factor (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (he : e ∈ B) (hl : Loose B e) (hj : l.Below j J)
    (heq : ∀ᶠ i in l.L, m i e = s.B i (j i)) (ρ : Pins s) :
    l.O (-4) (fun i => value A ∅ B ρ m i -
      s.x i (j i) * value A ∅ (B.erase e) ρ m i) := by
  have hc : l.Centre J (writeOn m {e} (s.centered j)) e :=
    .inr ⟨j,hj,Eventually.of_forall fun _ => if_pos (mem_singleton_self _)⟩
  apply (h.loose hb H (hm.shift hj e) he hl hc ρ).of_eq
  filter_upwards [heq] with i hi
  rw [value,value,value,density,density,density,← mass_smul,← mass_sub]
  apply mass_congr
  intro x _
  rw [rewrite_one he,word_erase he,hi,Tower.centered,Tower.X]
  ring

theorem Regular.page_factor (h : l.Regular J) (hb : pts B ⊆ A) (H : Class ∅ B 2)
    (hm : l.Raw J B m) (hu : u ∈ A) (hv : v ∈ A) (hd : u ≠ v)
    (he : ({u,v} : Edge ℕ) ∉ B) (hj : l.Below j J) (ha : a ∉ A) (ρ : Pins s) :
    l.O (-4) (fun i => value (insert a A) ∅ (B ∪ page u v a) ρ
        (writeOn m (page u v a) (s.edges j)) i -
      s.x i (j i)^2 * value A ∅ B ρ m i) := by
  let D := B ∪ page u v a
  let n := writeOn m (page u v a) (s.edges j)
  have ha' : a ∉ pts B := fun h' => ha (hb h')
  have hua := touch hu ha
  have hva := touch hv ha
  have H' : Class ∅ D 2 := H.push ha' (not_mem_empty _) hd hua hva (.inl (not_mem_empty _))
  have hd' : pts D ⊆ insert a A := by
    unfold D; rw [on_union]
    exact union_subset (hb.trans (subset_insert _ _))
      (page_in (mem_insert_of_mem hu) (mem_insert_of_mem hv) (mem_insert_self _ _))
  have hl := loose_new_left H.sound ha' hua hva he
  have hr : Loose D {v,a} := by
    unfold D
    rw [show page u v a = page v u a from pair_comm _ _]
    exact loose_new_left H.sound ha' hva hua (by rwa [pair_comm])
  have hu' : ({u,a} : Edge ℕ) ∈ page u v a := by simp [page]
  have hv' : ({v,a} : Edge ℕ) ∈ page u v a := by simp [page]
  have hv'' : ({v,a} : Edge ℕ) ∈ D.erase {u,a} := by
    refine mem_erase.mpr ⟨?_,mem_union_right _ hv'⟩
    intro heq
    have := endpoints_cases heq
    omega
  have hn : l.Raw J D n := hm.join hj _
  have h₁ := h.factor hd' H' hn (mem_union_right B hu') hl hj
    (Eventually.of_forall fun _ => if_pos hu') ρ
  have h₂ := h.factor ((pts_mono (erase_subset _ _)).trans hd') (H'.sub (erase_subset _ _))
    (hn.sub (erase_subset _ _)) hv'' (hr.sub (erase_subset _ _)) hj
    (Eventually.of_forall fun _ => if_pos hv') ρ
  have hh : (D.erase {u,a}).erase {v,a} = B := by
    ext e
    have ht : e ∈ B → e ∉ page u v a := fun h' => disjoint_left.mp (page_free ha') h'
    simp only [D,mem_erase,mem_union,page,mem_insert,mem_singleton] at ht ⊢
    tauto
  have hx := (h.read.x_bound hj).soft
  have h₃ := (hx.pow 2).mulL (((l.dilute_close A).soft.mulR (hm.rate h.read hb ρ)).up
    (by decide : (-8:ℤ) ≤ -4))
  apply ((h₁.add (hx.mulL h₂)).add h₃).of_eq
  filter_upwards with i
  have hn' : value (insert a A) ∅ ((D.erase {u,a}).erase {v,a}) ρ n i =
      s.dilute A i * value A ∅ B ρ m i := by
    have hw : word B (n i) = word B (m i) :=
      word_eq fun _ he' => if_neg (disjoint_left.mp (page_free ha') he')
    rw [hh,value,density,hw,mass_drop ha (empty_subset _) _ (word_local hb _)]
    rfl
  rw [hn']
  ring

end Cut
end Triadic.Fine
