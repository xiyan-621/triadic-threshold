import Triadic.Damping

/-! # What remains of the fresh polynomial after removing the leaf term -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.back (s : Tower) (A R : SetOf) (D : Edges) (v i j : ℕ) :=
  if Held R D v then 0 else s.a A i j

def lag {s : Tower} (A R : SetOf) (D : Edges) (u v : ℕ) (K : Kernel s) : Factor s :=
  fun i x => if Held R D v then 0 else s.dilute A i * K i (edge x {u,v})

end Triadic.Fine
