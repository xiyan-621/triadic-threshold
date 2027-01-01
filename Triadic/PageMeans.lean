import Triadic.WingStep

/-! # Whole pages with two uncentred legs -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

variable {r z w : ℝ}

theorem page_solo (h : l.Regular J) (p : LastPage A B u v a) (hm : l.Raw J B m)
    (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (avgPins A ∅ ρ (fun i x => words B m i x * s.X i (j i) (edge x {v,a}))) 0 := by
  let n := writeOn m {{a,v}} (s.centered j)
  have he : ({a,v} : Edge ℕ) ∈ insert {a,v} B := mem_insert_self _ _
  have hc : l.Centre J n {a,v} := hj.X.centre fun _ => if_pos (mem_singleton_self _)
  have hh := h.loose p.wing.dom p.wing.ok (hm.mark hj.X.dated _) he p.wing.loose hc ρ
  apply (hj.near.prec.tiny hh (by decide)).of_eq
  filter_upwards with i
  apply mass_congr
  intro x _
  dsimp only [words]
  rw [write_one p.clear,pair_comm a v]
  rfl

theorem page_BB (h : l.Regular J) (p : LastPage A B u v a)
    (hm : l.Raw J B m) (hz : l.SpineValue J ε A B u v ρ m z)
    (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (hG : l.Near ε (value A ∅ B ρ m) w)
    (h₀ : l.Near ε (pageMean A B u v a ρ m (s.innov j) (s.innov k)) r) :
    l.Near ε (pageMean A B u v a ρ m (s.edges j) (s.edges k))
      (r + z + two.root^2 * w) := by
  have h₁ := page_XX h p hm hz hj hk h₀
  have h₂ := hk.near.mul (page_solo h p.flip hm hj ρ)
  have h₃ := hj.near.mul (page_solo h p hm hk ρ)
  have h₄ := (hj.near.mul hk.near).mul hG
  apply ((((h₁.add h₂).add h₃).add h₄).change (b := r + z + two.root^2 * w) (by ring)).of_eq
  filter_upwards with i
  simp only [pageMean,avgPins,value,density,← mass_smul,← mass_add]
  exact mass_congr fun _ _ => by dsimp only [Tower.edges,Tower.centered,Tower.X,words];ring

theorem page_equal (p : LastPage A B u v a) (ρ : Pins s) (m : Ink s) (K : Kernel s) :
    pageMean A B u v a ρ m K K =
      value A ∅ (B ∪ page u v a) ρ (writeOn m (page u v a) K) := by
  funext i
  refine mass_congr fun x _ => ?_
  dsimp only [words]
  rw [write_page p.forked.uv p.forked.ua p.free,edge_duo,edge_duo,path,mul_assoc]

theorem page_ZZ (h : l.Regular J) (p : LastPage A B u v a)
    (hm : ∀ e ∈ B, l.ObservedZ J m e) (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (ρ : Pins s) :
    l.Near ε (pageMean A B u v a ρ m (s.innov j) (s.innov k)) 0 := by
  let n := writeOn (writeOn m {{a,v}} (s.innov k)) {{u,a}} (s.innov j)
  have he : insert ({u,a} : Edge ℕ) (insert {a,v} B) = B ∪ page u v a := by
    rw [page,pair_comm a v,union_comm]
    ext;simp
  have hm' : ∀ e ∈ B ∪ page u v a, l.ObservedZ J n e := by
    rw [← he]
    intro e he
    by_cases h₁ : e ∈ ({{u,a}} : Edges)
    · exact ⟨j,hj.le,Eventually.of_forall fun _ => if_pos h₁⟩
    by_cases h₂ : e ∈ ({{a,v}} : Edges)
    · exact ⟨k,hk.le,Eventually.of_forall fun _ => (if_neg h₁).trans (if_pos h₂)⟩
    have h₃ : e ∈ B := by simp only [mem_insert,mem_singleton] at he h₁ h₂;tauto
    obtain ⟨r,hr,hh⟩ := hm _ h₃
    exact ⟨r,hr,hh.mono fun _ hi => (if_neg h₁).trans ((if_neg h₂).trans hi)⟩
  have hh := h.read.all_noise p.whole_dom p.whole.can hm' ρ
  have hc := p.whole.bound _ Subset.rfl ⟨_,mem_union_left _ p.spine⟩
  apply (hj.near.prec.tiny hh (by omega)).of_eq
  filter_upwards with i
  rw [← he]
  apply mass_congr
  intro x _
  dsimp only [words,n]
  rw [write_one p.wing.absent,write_one p.clear,pair_comm a v,mul_right_comm]

end Cut
end Triadic.Fine
