import Triadic.Contribution

/-! # All the proper subgraphs of a four-cycle -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


theorem opposite_lit (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (ρ : Pins s) :
    l.Contribution ε A ρ (fun i x => lit s j u v i x * lit s j a b i x) 0 := by
  let D : Edges := {{u,v},{a,b}}
  have hd : pts D ⊆ A := by
    simp [D,subset_iff,mem_pts,p.all];tauto
  have hn : ({u,v} : Edge ℕ) ∉ ({{a,b}} : Edges) := by
    intro he
    have := endpoints_cases (mem_singleton.mp he)
    have := p.ua;have := p.ub
    omega
  have he : pts (D.erase {u,v}) = {a,b} := by
    rw [show D.erase {u,v} = {{a,b}} from erase_insert hn];ext;simp
  have hh := isolated_X h.read (empty_subset _) hd (.inl rfl)
    (major_solid h.read hj.le _) (mem_insert_self _ _) p.uv
    (by simp [Held,he,p.ua,p.ub]) (by simp [Held,he,p.va,p.vb])
    ⟨j,hj.le,Eventually.of_forall fun _ => rfl⟩ ρ
  apply (hj.near.prec.tiny (times_t_sq hh) (by decide)).of_eq
  filter_upwards with i
  congr 1
  exact mass_congr fun _ _ => by simp only [lit,D,word,prod_insert hn,prod_singleton];rfl

theorem three_lit (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (ρ : Pins s) :
    l.Contribution ε A ρ (fun i x => lit s j u a i x * (lit s j a b i x * lit s j v b i x)) 0 := by
  have hf := p.path_base.flat.sub (subset_insert _ _)
  have hc : 5 ≤ credit ∅ (threePath u v a b) := by
    have he : pts (threePath u v a b) = {u,v,a,b} := by
      ext;simp [mem_pts,threePath];tauto
    rw [credit,sdiff_empty,he,threePath,card_insert_of_not_mem p.first,
      card_insert_of_not_mem p.tail,card_singleton,card_insert_of_not_mem
      (by simp [p.uv,p.ua,p.ub]),card_insert_of_not_mem (by simp [p.va,p.vb]),card_pair p.ab]
    norm_num
  have hm := loop_mixed p hj.X hj.X hj.X
  have hh := h.high (empty_subset _) p.path_base.inside
    ⟨p.path_base.small,fun _ => ⟨hf,hc⟩⟩ ⟨_,mem_insert_self _ _⟩ hm ρ
  apply (hj.near.prec.small (times_t_sq hh)).of_eq
  filter_upwards with i
  congr 1
  exact mass_congr fun _ _ => by
    rw [p.path_word];simp only [chainInk,ite_self];rfl

theorem four_lit (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (ρ : Pins s) :
    l.Contribution ε A ρ (fun i x => lit s j u v i x * lit s j u a i x *
      lit s j a b i x * lit s j v b i x) (4*two.root) := loop_four h p hj ρ

end Cut
end Triadic.Fine
