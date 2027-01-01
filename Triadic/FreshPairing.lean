import Triadic.SafeNext

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R g h : SetOf} {D : Edges}
  {d : ℤ} {m : Ink s} {u v k : ℕ}

theorem Counts.single (hc : l.Counts J R k true d) (p : NewPage A R D u v k)
    (hm : l.Mixed J D m) (hj : l.Below j J) (hg : g ∈ parts u v) (ρ : Pins s) :
    l.Pairing true d A R ρ (words D m) (legOne A g (s.centered j)) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  have q := p.add ha hg
  have hne : (D ∪ spokes g a).Nonempty := by
    obtain ⟨w,hw⟩ := part_ne hg
    exact ⟨{w,a},mem_union_right _ (mem_image_of_mem _ hw)⟩
  exact leg_one_fill p.roots p.dom ha ((part_sub hg).trans (pair_in p.cu p.cv))
    (hc q.roots q.dom ⟨q.ok,by simp⟩ hne (p.ink ha hg hm hj) ρ)

theorem Counts.double (hc : l.Counts J R k true d) (p : NewPage A R D u v k)
    (hm : l.Mixed J D m) (hj : l.Below j J) (hg : g ∈ parts u v) (hh : h ∈ parts u v)
    (ρ : Pins s) :
    l.Pairing true d A R ρ (words D m) (legTwo A g h (s.centered j)) := by
  obtain ⟨a,ha⟩ := A.exists_not_mem
  obtain ⟨b,hb⟩ := (insert a A).exists_not_mem
  have q := p.add ha hg
  have r := q.add hb hh
  have hne : (D ∪ spokes g a ∪ spokes h b).Nonempty := by
    obtain ⟨w,hw⟩ := part_ne hh
    exact ⟨{w,b},mem_union_right _ (mem_image_of_mem _ hw)⟩
  exact leg_two_fill p.roots p.dom ha hb ((part_sub hg).trans (pair_in p.cu p.cv))
    ((part_sub hh).trans (pair_in p.cu p.cv))
    (hc r.roots r.dom ⟨r.ok,by simp⟩ hne (q.ink hb hh (p.ink ha hg hm hj) hj) ρ)

theorem Counts.fresh (hc : l.Counts J R k true d) (hs : l.Readable J)
    (p : NewPage A R D u v k) (hm : l.Mixed J D m) (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true d A R ρ (words D m) (fun i => s.freshPart A u v i (j i)) := by
  have hx := (hs.x_bound hj).soft
  have h₁ := (((hc.single p hm hj (g := {u}) (by simp [parts]) ρ).smul hx).add
    ((hc.single p hm hj (g := {v}) (by simp [parts]) ρ).smul hx)).add
      (hc.single p hm hj (g := {u,v}) (by simp [parts]) ρ)
  let F := fun (i : ℕ) (x : Map (s.V i)) (g r : SetOf) =>
    (coeff g (s.x i (j i)) * coeff r (s.x i (j i))) * legTwo A g r (s.centered j) i x
  have h₂ := Pairing.sum (S := parts u v) (F := fun i x g => ∑ r ∈ parts u v, F i x g r)
    fun g hg => Pairing.sum (S := parts u v) (F := fun i x => F i x g)
      fun r hr => (hc.double p hm hj hg hr ρ).smul
        (((hs.coeff_rate hj g).mulR (hs.coeff_rate hj r)).soft)
  have hh := (h₁.smul (hs.lin_rate hj).soft).add (h₂.smul (l.rateC.div 2).soft)
  apply hh.congr
  refine Eventually.of_forall fun i x _ => ?_
  rw [Tower.freshPart,s.first_eq i j _ _ p.diff,s.second_eq i j _ _ p.diff]

theorem empty_old (hs : l.Readable J) (p : NewPage A R D u v k)
    (hm : l.Mixed J D m) (hj : l.Below (fun i => j i+1) J) (ρ : Pins s)
    (ht : Tame R (insert {u,v} D))
    (he : ∀ᶠ i in l.L, ∀ x ∈ pinned A R (ρ i), s.common i (j i) (x u) (x v) =
        s.remaining A u v i (j i) x) :
    l.Pairing true (-4) A R ρ (words D m) (fun i x =>
      s.rawGap A u v i (j i) x - s.bias i (j i)) := by
  have h₁ := pair_direct (ρ := ρ)
    (φ := fun i x => s.oddsError u v i (j i) x) (d := -4) hs p.roots p.dom p.ok.tame
    (hm.major hs) (fun x hx => raw_diff (x := fun i => x i u) (y := fun i => x i v)
      hs hj.prev (pin_ne hx p.cu p.cv p.diff))
  have h₂ := pair_direct (ρ := ρ)
    (φ := fun i => s.finitePart A u v i (j i)) (d := -8) hs p.roots p.dom p.ok.tame
    (hm.major hs) (fun x hx => hs.finite_rate (ξ := x) hj.prev (pin_ne hx p.cu p.cv p.diff) A)
  have h₃ := pair_singleton (ρ := ρ)
    (φ := fun i x => s.rawOdds i (j i) (x u) (x v) / s.t i^2) hs p.roots p.dom p.absent
    p.cu p.cv ht (hm.major hs) (hs.majorB hj) (d := -4) (fun x hx =>
      (raw_rate (x := fun i => x i u) (y := fun i => x i v) hs hj.prev
        (pin_ne hx p.cu p.cv p.diff)).div_t 2)
  apply ((h₁.add (h₂.up (by decide))).sub h₃).congr
  filter_upwards [he] with i hi
  intro x hx
  rw [Tower.rawGap,edge_duo,Tower.X,sub_right_comm _ (s.x i (j i+1)),
    show s.B i (j i+1) (duo (x u) (x v)) - s.Z i (j i+1) (duo (x u) (x v)) =
      _ from s.W_step i (j i) (x u) (x v),s.cone_A,Tower.oddsError,Tower.offers,hi x hx,
    s.fresh_eq hx,Tower.bias]
  ring

end Triadic.Fine.Cut
