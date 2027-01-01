import Triadic.WedgeSite

/-! # The unique first-order collision in the two-edge path -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def solid {s : Tower} (K : Kernel s) : Ink s := fun i _ => K i

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem SignedAt.arm (hk : l.SignedAt J ε K) (p : ForkAt A u v a) :
    l.Mixed J {{u,a}} (solid K) := by
  intro e he
  have h := hk.centre (m := solid K) (e := e) (fun _ => rfl)
  exact h.imp_right fun hx => ⟨he,by rw [mem_singleton.mp he];exact p.atom,hx⟩

theorem wedge_hit (h : l.Regular J) (p : ForkAt A u v a) (hk : l.SignedAt J ε K)
    (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words {{u,a}} (solid K) i x * strip (s.edges j) u v a i x)) (two.root^2) := by
  have H := p.repl.base p.geometry.2.1
  rw [p.erase] at H
  rw [sq]
  apply h.collision H.inside H.small (hk.arm p).raw (mem_singleton_self _) p.old_edge
    p.cv p.va p.replaced hj hk.dated
  let n := writeOn (solid K) {{v,a}} (s.edges j)
  have hne : ({u,a} : Edge ℕ) ≠ {v,a} := ne_of_mem_of_not_mem (mem_singleton_self _) p.old_edge
  rw [show (insert ({v,a} : Edge ℕ) ({{u,a}} : Edges)).erase {u,a} = ({{v,a}} : Edges) by
    rw [pair_comm,erase_insert (by simpa using hne)]]
  have h₁ : Class ∅ {{v,a}} 2 := (H.small.chord p.va).sub (singleton_subset_iff.mpr
    (mem_insert_self _ _))
  have h₂ : l.Raw J {{v,a}} n := ((hk.arm p).raw.add hj.le {v,a}).sub
    (singleton_subset_iff.mpr (mem_insert_self _ _))
  have h₃ : pts ({{v,a}} : Edges) ⊆ A := by
    rw [show pts ({{v,a}} : Edges) = {v,a} by ext;simp]
    exact pair_in p.cv p.ca
  have hl : Loose ({{v,a}} : Edges) {v,a} :=
    (basic_page p.uv.symm p.va p.ua).2.1 _ (mem_insert_self _ _)
      |>.sub (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hh := hj.near.prec.mass_empty A ρ n
  apply Near.change (a := two.root*1) _ (mul_one _)
  refine h.reduce h₃ h₁ h₂ (mem_singleton_self _) hl hj
    (Eventually.of_forall fun _ => if_pos (mem_singleton_self _)) ?_
  rw [erase_singleton]
  exact hh

theorem wedge_other (h : l.Regular J) (p : ForkAt A u v a) (hk : l.SignedAt J ε K)
    (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words {{u,a}} (solid K)) (fun i x =>
      s.reuse A u v j i x - strip (s.edges j) u v a i x) := by
  have H := p.repl.base p.geometry.2.1
  rw [p.erase] at H
  let F := fun i (x : Map (s.V i)) b => strip (s.edges j) u v b i x
  have hh (b) (hb : b ∈ (A \ {u,v}).erase a) :
      l.Pairing true (-8) A ∅ ρ (words {{u,a}} (solid K)) (strip (s.edges j) u v b) := by
    obtain ⟨hba,hb⟩ := mem_erase.mp hb
    obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
    have h₁ : ({u,b} : Edge ℕ) ∉ ({{u,a}} : Edges) := by
      intro he
      have := endpoints_cases (mem_singleton.mp he)
      omega
    have h₂ : ({v,b} : Edge ℕ) ∉ ({{u,a}} : Edges) := by
      intro he
      have := endpoints_cases (mem_singleton.mp he)
      have := p.uv
      have := p.va
      omega
    have hne : ({v,b} : Edge ℕ) ≠ {u,b} := by
      intro he;have := endpoints_cases he;have := p.uv;omega
    apply (two_gates h.read hj.le H.inside (hk.arm p).raw (pair_in p.cu hb)
      (pair_in p.cv hb) h₁ h₂ hne (Controlled.one l A ρ)).congr
    exact Eventually.of_forall fun _ _ _ => by rw [s.strip_gate,mul_one]
  apply (Pairing.sum (S := (A \ {u,v}).erase a) (F := F) hh).congr
  exact Eventually.of_forall fun i x _ => (sum_erase_eq_sub (f := F i x) p.old).symm

theorem wedge_reuse (h : l.Regular J) (p : ForkAt A u v a) (hk : l.SignedAt J ε K)
    (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words {{u,a}} (solid K) i x * s.reuse A u v j i x)) (two.root^2) := by
  apply (wedge_hit h p hk hj ρ).replace (d := -4) _ (by decide)
  apply (times_t_sq (wedge_other h p hk hj ρ)).of_eq
  exact Eventually.of_forall fun _ => by simp only [avgPins,mul_sub,mass_sub]

end Cut
end Triadic.Fine
