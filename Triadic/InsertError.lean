import Triadic.LocalBounds

/-! # Quadratic correction for replacing one centred edge -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower)

def oldPart (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  s.c i * (s.offers u v i j x - bookCount (s.remaining A u v i j x))

def secondPart (u v i j : ℕ) (x : Map (s.V i)) :=
  (s.c i^2 * quadratic (s.offers u v i j x) -
    s.B i (j+1) (duo (x u) (x v)) * (s.c i * s.offers u v i j x)) / s.t i^2

def oddsError (u v i j : ℕ) (x : Map (s.V i)) :=
  s.rawOdds i j (x u) (x v) - s.c i * s.offers u v i j x

theorem raw_identity {A R : SetOf} {i : ℕ} {x ρ : Map (s.V i)} (hx : x ∈ pinned A R ρ)
    (u v j : ℕ) :
    s.rawGap A u v i j x - s.bias i j - s.oldPart A u v i j x - s.secondPart u v i j x =
      s.finitePart A u v i j x +
      (s.oddsError u v i j x - s.c i^2*quadratic (s.offers u v i j x)/s.t i^2) -
      s.B i (j+1) (duo (x u) (x v)) * (s.oddsError u v i j x / s.t i^2) := by
  have hh := s.W_step i j (x u) (x v)
  rw [s.cone_A] at hh
  rw [rawGap,edge_duo,X,bias,oldPart,secondPart,oddsError]
  unfold W at hh
  rw [sub_right_comm _ (s.x i (j+1)),hh,mul_sub (s.c i) (s.offers _ _ _ _ _),
    s.fresh_eq hx u v j]
  ring

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R : SetOf} {B : Edges}
  {k u v : ℕ} {b : Bool} {m : Ink s}

theorem pair_rest (hs : l.Readable J) (H : Replacement A R B u v k b)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-8) A R ρ (words (without B u v) m)
      (fun i x => s.rawGap A u v i (j i) x - s.bias i (j i) -
        s.oldPart A u v i (j i) x - s.secondPart u v i (j i) x) := by
  have p := H.basic
  have hm' := hm.major hs
  have h₁ : l.Pairing true (-8) A R ρ (words (without B u v) m)
      (fun i x => s.finitePart A u v i (j i) x +
        (s.oddsError u v i (j i) x - s.c i^2*quadratic (s.offers u v i (j i) x)/s.t i^2)) := by
    apply pair_direct hs H.roots p.dom p.ok.tame hm'
    intro x hx
    have hxy := pin_ne hx p.cu p.cv p.diff
    exact (hs.finite_rate (ξ := x) hj.prev hxy A).add
      (raw_series (x := fun i => x i u) (y := fun i => x i v) hs hj.prev hxy)
  have ht : Tame R (insert {u,v} (without B u v)) := by
    rw [without,insert_erase H.mem];exact H.level.tame
  have h₂ := pair_singleton (ρ := ρ)
    (φ := fun i x => s.oddsError u v i (j i) x / s.t i^2) hs H.roots p.dom p.absent
    p.cu p.cv ht hm' (hs.majorB hj) (d := -8) (fun x hx =>
      (raw_diff (x := fun i => x i u) (y := fun i => x i v) hs hj.prev
        (pin_ne hx p.cu p.cv p.diff)).div_t 2)
  exact (h₁.sub h₂).congr (Eventually.of_forall fun _ _ hx => s.raw_identity hx _ _ _)

theorem pair_quadratic (hs : l.Readable J) (H : Replacement A R B u v k b)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-4) A R ρ (words (without B u v) m)
      (fun i => s.secondPart u v i (j i)) := by
  have p := H.basic
  have hm' := hm.major hs
  have hh (x : Pins s) (hx : ∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) :
      l.O 0 (fun i => s.offers u v i (j i) (x i)) :=
    (hs.common_rate (x := fun i => x i u) (y := fun i => x i v) hj.prev
      (pin_ne hx p.cu p.cv p.diff)).book
  have h₁ := pair_direct (ρ := ρ) (φ := fun i x =>
      s.c i^2 * quadratic (s.offers u v i (j i) x)/s.t i^2) hs H.roots p.dom p.ok.tame hm'
    (fun x hx => ((l.rateC.soft.pow 2).mulR (hh x hx).quad).div_t 2)
  have ht : Tame R (insert {u,v} (without B u v)) := by
    rw [without,insert_erase H.mem];exact H.level.tame
  have h₂ := pair_singleton (ρ := ρ) (φ := fun i x => s.c i*s.offers u v i (j i) x/s.t i^2)
    hs H.roots p.dom p.absent p.cu p.cv ht hm' (hs.majorB hj)
    (fun x hx => (l.rateC.soft.mulR (hh x hx)).div_t 2)
  exact (h₁.sub h₂).congr (Eventually.of_forall fun i x _ => by
    dsimp only [Tower.secondPart];ring)

end Cut
end Triadic.Fine
