import Triadic.CommonTests

/-! # Substitution at a general edge with no flatness requirement -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem response_pair (hs : l.Readable J) (hj : l.Below (fun i => j i+1) J)
    (hb : pts B ⊆ A) (hm : l.Raw J B m) (hu : u ∈ A) (hv : v ∈ A) (hd : u ≠ v)
    (he : ({u,v} : Edge ℕ) ∉ B) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words B m)
      (fun i x => s.B i (j i+1) (edge x {u,v}) - s.Z i (j i+1) (edge x {u,v}) -
        s.c i * s.offers u v i (j i) x) := by
  have h₁ := pair_direct (ρ := ρ)
    (φ := fun i x => s.oddsError u v i (j i) x) (d := -4) hs (empty_subset _) hb (.inl rfl)
    (hm.major hs) (fun x hx => raw_diff (x := fun i => x i u) (y := fun i => x i v)
      hs hj.prev (pin_ne hx hu hv hd))
  have h₂ := pair_singleton (ρ := ρ)
    (φ := fun i x => s.rawOdds i (j i) (x u) (x v) / s.t i^2) hs (empty_subset _) hb he
    hu hv (.inl rfl) (hm.major hs) (hs.majorB hj) (d := -4) (fun x hx =>
      (raw_rate (x := fun i => x i u) (y := fun i => x i v) hs hj.prev
        (pin_ne hx hu hv hd)).div_t 2)
  apply (h₁.sub h₂).congr
  refine Eventually.of_forall fun i x _ => ?_
  rw [edge_duo,← Tower.W,s.W_step,s.cone_A,Tower.oddsError]
  ring

theorem Pairing.at_edge {d : ℤ} {b : Bool} {K : Kernel s} (he : e ∈ B)
    (h : l.Rate b d (value A R B ρ (writeOn m {e} K))) :
    l.Pairing b d A R ρ (words (B.erase e) m) (fun i x => K i (edge x e)) := by
  apply h.of_eq
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => (rewrite_one he _ _ _ _).symm

theorem Pairing.finish_edge {d : ℤ} {b : Bool} (he : e ∈ B)
    (h : l.Pairing b d A R ρ (words (B.erase e) m) (fun i x => m i e (edge x e))) :
    l.Rate b d (value A R B ρ m) := by
  apply Rate.of_eq h
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => by
    rw [word_erase he,mul_comm];rfl

theorem Raw.offset (h : l.Raw J B m) (hs : l.Readable J) (he : e ∈ B)
    (hz : ¬l.ObservedZ J m e) :
    ∃ k r, l.Below k J ∧ l.O 0 r ∧ ∀ᶠ i in l.L, ∀ z, m i e z = s.B i (k i) z - r i := by
  rcases h _ he with (h|⟨k,hk,h⟩)|⟨k,hk,h⟩
  · exact (hz h).elim
  · exact ⟨k,_,hk,(hs.x_bound hk).soft,h.mono fun i hi z => by rw [hi,Tower.X]⟩
  exact ⟨k,_,hk,Rate.zero,h.mono fun i hi z => by rw [hi,sub_zero]⟩

theorem Cancel.dense_edge (h : l.Cancel J (U.erase {u,v})) (hs : l.Readable J)
    (hb : pts B ⊆ A) (H : Class ∅ B 2) (hu : Covered U B) (hm : l.Raw J B m)
    (hf : f ∈ B) (hl : Loose B f) (hcf : l.Centre J m f)
    (he : ({u,v} : Edge ℕ) ∈ B) (hne : f ≠ {u,v})
    (hz : ¬l.ObservedZ J m {u,v}) (ρ : Pins s)
    (hn : ∀ k, l.Below k J → l.O (-4)
      (value A ∅ B ρ (writeOn m {{u,v}} (fun i => s.Z i (k i))))) :
    l.O (-4) (value A ∅ B ρ m) := by
  obtain ⟨k,r,hk,hr,heq⟩ := hm.offset hs he hz
  let D := B.erase {u,v}
  have hd : D ⊆ B := erase_subset _ _
  have p : Site A D u v f :=
    ⟨(pts_mono hd).trans hb,H.sub hd,hb (left_pt he),hb (right_pt he),distinct H.sound he,
      mem_erase.mpr ⟨hne,hf⟩,hne,by rwa [show insert ({u,v} : Edge ℕ) D = B from insert_erase he]⟩
  have hd' := hu.remove {u,v}
  have hd₀ : l.O (-4) (avgPins A ∅ ρ (words D m)) :=
    h p.dom p.ok hd' (hm.sub hd) p.mem p.flat_at hcf ρ
  have h₀ := Pairing.constant hd₀ hr
  apply Pairing.finish_edge he
  rcases l.cases (fun i => k i = 0) with hk'|hk'
  · apply ((Pairing.at_edge he (hn k hk)).sub h₀).congr
    filter_upwards [heq,hk'] with i hi hi'
    intro x _
    rw [hi,hi',s.Z_zero]
    simp [Tower.B,Tower.A,s.zero]
  let j := fun i => k i-1
  have hj : ∀ᶠ i in l.L, j i+1 = k i := hk'.mono fun _ hi =>
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
  have hj' : l.Below (fun i => j i+1) J := (hj.and hk).mono fun _ h => h.1.le.trans h.2
  have h₁ := Cancel.offers h hs hj'.prev p hd' (not_mem_erase _ _) (hm.sub hd) hcf ρ
  have h₂ := response_pair hs hj' p.dom (hm.sub hd) p.cu p.cv p.diff (not_mem_erase _ _) ρ
  apply (((h₂.add (h₁.smul l.rateC.soft)).add (Pairing.at_edge he (hn k hk))).sub h₀).congr
  filter_upwards [heq,hj] with i hi hji
  intro x _
  rw [hi,hji]
  ring

end Cut
end Triadic.Fine
