import Triadic.Pairing

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

variable {s : Tower} {A R : SetOf} {K : Kernel s} {u v a b : ℕ}

def strip (K : Kernel s) (u v a : ℕ) : Factor s :=
  fun i x => piece x (path (K i) (x u) (x v)) a

def firstPage (K : Kernel s) (u v : ℕ) : Factor s :=
  fun i x => cone (K i) (x u) (x v)
def bothPages (K : Kernel s) (u v : ℕ) : Factor s :=
  fun i x => squareBook (K i) (x u) (x v)

def fresh (A : SetOf) (K : Kernel s) (u v : ℕ) : Factor s :=
  fun i x => single (unused A x) (path (K i) (x u) (x v))
def freshTwo (A : SetOf) (K : Kernel s) (u v : ℕ) : Factor s :=
  fun i x => twin (unused A x) (path (K i) (x u) (x v)) (path (K i) (x u) (x v))

namespace Cut
variable {l : Cut s} {ρ : Pins s} {d : ℤ} {η φ : Factor s} {m : Ink s}
  {B : Edges} {t : Bool}

theorem Pairing.first (hu : u ∈ A) (hv : v ∈ A)
    (h : l.Pairing t d A R ρ η (fresh A K u v))
    (g : ∀ a ∈ A \ {u,v}, l.Pairing t d A R ρ η (strip K u v a)) :
    l.Pairing t d A R ρ η (firstPage K u v) := by
  have hh := Pairing.sum (F := fun i x a => strip K u v a i x) g
  exact (h.add hh).congr (Eventually.of_forall fun _ _ hx => single_split hx hu hv _)

theorem Pairing.both (hu : u ∈ A) (hv : v ∈ A)
    (h : l.Pairing t d A R ρ η (freshTwo A K u v))
    (g : ∀ a ∈ A \ {u,v}, l.Pairing t d A R ρ η
      (fun i x => strip K u v a i x * firstPage K u v i x))
    (p : ∀ a ∈ A \ {u,v}, ∀ b ∈ A \ {u,v}, l.Pairing t d A R ρ η
      (fun i x => strip K u v a i x * strip K u v b i x)) :
    l.Pairing t d A R ρ η (bothPages K u v) := by
  let L := A \ {u,v}
  let F := fun i (x : Map (s.V i)) a b => strip K u v a i x * strip K u v b i x
  have h₁ := Pairing.sum (F := fun i x a => strip K u v a i x * firstPage K u v i x) g
  have h₂ := Pairing.sum (F := fun i x a => ∑ b ∈ L, F i x a b) (S := L)
    (fun a ha => Pairing.sum (F := fun i x => F i x a) (p a ha))
  have h₃ := Pairing.sum (F := fun i x a => F i x a a) (S := L) (fun a ha => p a ha a ha)
  apply ((((h.add h₁).add h₁).sub h₂).sub h₃).congr
  refine Eventually.of_forall fun i x hx => ?_
  simp only [bothPages,freshTwo,squareBook,twin_split hx hu hv,strip,firstPage,cone,F,L,mul_sum,sum_mul]
  rw [sum_comm]

theorem Pairing.fresh (ha : a ∉ A) (hr : R ⊆ A) (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) (hb : pts B ⊆ A) (hf : ∀ i, Local A (φ i))
    (h : l.Rate t d (integral (Insert.insert a A) R (B ∪ page u v a) ρ φ
      (writeOn m (page u v a) K))) :
    l.Pairing t d A R ρ (mix φ B m) (Fine.fresh A K u v) := by
  apply h.of_eq
  refine Eventually.of_forall fun i => ?_
  have ha' : a ∉ pts B := fun h => ha (hb h)
  unfold integral avgPins mix Fine.fresh
  rw [fill_path hr ha hu hv ((hf i).mul (word_local hb _))]
  exact mass_congr fun x _ => by rw [write_page huv (touch hu ha) ha',mul_assoc]

theorem Pairing.freshTwo (ha : a ∉ A) (hb : b ∉ Insert.insert a A)
    (hr : R ⊆ A) (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) (hd : pts B ⊆ A) (hf : ∀ i, Local A (φ i))
    (h : l.Rate t d (integral (Insert.insert b (Insert.insert a A)) R (B ∪ page u v a ∪ page u v b)
      ρ φ (writeOn (writeOn m (page u v a) K) (page u v b) K))) :
    l.Pairing t d A R ρ (mix φ B m) (Fine.freshTwo A K u v) := by
  apply h.of_eq
  refine Eventually.of_forall fun i => ?_
  have ha' : a ∉ pts B := fun h => ha (hd h)
  have hb' : b ∉ pts (B ∪ page u v a) := by
    rw [on_union]
    exact fun h => hb (union_subset (hd.trans (subset_insert _ _))
      (page_in (mem_insert_of_mem hu) (mem_insert_of_mem hv) (mem_insert_self _ _)) h)
  unfold integral avgPins mix Fine.freshTwo
  rw [fill_square hr ha hb hu hv ((hf i).mul (word_local hd _))]
  exact mass_congr fun x _ => by
    rw [write_page huv (touch (mem_insert_of_mem hu) hb) hb',write_page huv (touch hu ha) ha']
    simp only [mul_assoc]

end Cut
end Triadic.Fine
