import Triadic.ExtraPage

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

def words {s : Tower} (B : Edges) (m : Ink s) : Factor s := fun i => word B (m i)
def Tower.centered (s : Tower) (j : ℕ → ℕ) : Kernel s := fun i => s.X i (j i)
def Tower.edges (s : Tower) (j : ℕ → ℕ) : Kernel s := fun i => s.B i (j i)
def legOne {s : Tower} (A g : SetOf) (K : Kernel s) : Factor s :=
  fun i x => single (unused A x) (leg g (K i) x)
def legTwo {s : Tower} (A g h : SetOf) (K : Kernel s) : Factor s :=
  fun i x => twin (unused A x) (leg g (K i) x) (leg h (K i) x)

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R g h : SetOf} {B D : Edges}
  {k u v a b : ℕ} {soft : Bool} {d : ℤ} {m : Ink s} {ρ : Pins s} {K : Kernel s}

theorem leg_one_fill (hr : R ⊆ A) (hd : pts D ⊆ A) (ha : a ∉ A) (hg : g ⊆ A)
    (hp : l.Rate soft d (value (insert a A) R (D ∪ spokes g a) ρ (writeOn m (spokes g a) K))) :
    l.Pairing soft d A R ρ (words D m) (legOne A g K) := by
  apply hp.of_eq
  refine Eventually.of_forall fun i => ?_
  unfold avgPins words legOne value density
  rw [fill hr ha (word_local hd _) (fun z => leg_local hg _ z)]
  exact mass_congr fun x _ => (write_spokes (fun h => ha (hd h)) (fun h => ha (hg h)) _ x).symm

theorem leg_two_fill (hr : R ⊆ A) (hd : pts D ⊆ A) (ha : a ∉ A)
    (hb : b ∉ insert a A) (hg : g ⊆ A) (hh : h ⊆ A)
    (hp : l.Rate soft d (value (insert b (insert a A)) R (D ∪ spokes g a ∪ spokes h b)
      ρ (writeOn (writeOn m (spokes g a) K) (spokes h b) K))) :
    l.Pairing soft d A R ρ (words D m) (legTwo A g h K) := by
  apply hp.of_eq
  have h₁ : b ∉ pts (D ∪ spokes g a) := by
    rw [on_union]
    intro h
    rcases mem_union.mp h with h|h
    · exact hb (mem_insert_of_mem (hd h))
    obtain ⟨e,he,hb'⟩ := mem_pts.mp h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    simp at hb'
    rcases hb' with rfl|rfl
    · exact hb (mem_insert_of_mem (hg hr))
    exact hb (mem_insert_self _ _)
  refine Eventually.of_forall fun i => ?_
  unfold avgPins words legTwo value density
  rw [fill_two hr ha hb (word_local hd _) (fun z => leg_local hg _ z) (fun z => leg_local hh _ z)]
  exact mass_congr fun x _ => by
    rw [write_spokes h₁ (fun h => hb (mem_insert_of_mem (hh h))),
      write_spokes (fun h => ha (hd h)) (fun h => ha (hg h)),mul_assoc]

end Cut
end Triadic.Fine
