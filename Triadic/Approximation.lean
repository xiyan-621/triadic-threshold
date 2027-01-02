import Triadic.WideBooks

/-!
# The weak input to the counting argument

At this point coefficients of the one- and two-page terms need only be
bounded up to a subpower factor. The residual is measured in the envelope
so the equation makes sense both on edges and on missing pairs.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.remainder (s : Tower) (i j k : ℕ) (b c : ℝ) (x y : s.V i) :=
  s.X i j (duo x y) - s.Z i j (duo x y) -
    b*cone (s.Z i k) x y - c*squareBook (s.Z i k) x y

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R S : SetOf} {B P U : Edges}
  {n u v : ℕ} {d : ℤ} {φ : Factor s} {m : Ink s} {b c : ℕ → ℝ}

def Weak (l : Cut s) (J j k : ℕ → ℕ) (b c : ℕ → ℝ) :=
  ∃ r, l.O (-1) r ∧ ∀ᶠ i in l.L, 0 ≤ r i ∧ ∀ x y, x ≠ y →
    |s.remainder i (j i) (k i) (b i) (c i) x y| ≤ r i * s.env i (J i) (duo x y)

def Approx (l : Cut s) (J : ℕ → ℕ) :=
  ∀ j, l.Below j J → ∃ k b c, l.Below k J ∧ l.O 0 b ∧ l.O 0 c ∧ l.Weak J j k b c

theorem Weak.mark (h : l.Weak J j k b c) (huv : u ≠ v) (S : SetOf) :
    l.Weight J (S ∪ {u,v}) {{u,v}} (-1) (fun i x =>
      s.remainder i (j i) (k i) (b i) (c i) (x u) (x v)) := by
  obtain ⟨r,hr,h⟩ := h
  have hu : u ∈ S ∪ ({u,v} : SetOf) := by simp
  have hv : v ∈ S ∪ ({u,v} : SetOf) := by simp
  refine ⟨fun _ => Local.eval hu hv _,r,hr,?_⟩
  filter_upwards [h] with i hi
  refine ⟨hi.1,fun x hx => ?_⟩
  rw [word,prod_singleton,edge_duo]
  exact hi.2 _ _ (fun he => huv ((inj_iff.mp hx).2 hu hv he))

theorem wide_step (h : l.WideLaw J (U.erase {u,v})) (hs : l.Readable J) (hp : l.Approx J)
    (hn : n ≤ 8) (hn' : 0 < n) (H : Support A R S B P n)
    (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (hl : Loose B {u,v}) (hx : l.ObservedX J m {u,v})
    (ρ : Pins s) : l.O (d-(n:ℤ)) (integral A R B ρ φ m) := by
  rcases absorb_or_open H.rs H.pins he hl with ha|ho
  · exact h.absorb hs hn H hw hm ha ρ
  obtain ⟨j,hj,hj'⟩ := hx
  obtain ⟨k,b,c,hk,hb,hc,hk'⟩ := hp j hj
  obtain ⟨h₁,h₂⟩ := wide_books h hs hn H hw hm he ho hk ρ
  have hz := h hn H hw (hm.zero {u,v} hj) ρ
  have h₃ := h.error hn hn' H hw hm he (hk'.mark (distinct H.sound he) S) ρ
  have h₀ : l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m)
      (fun i x => s.Z i (j i) (edge x {u,v})) := by
    apply Pairing.insert (fun i => s.Z i (j i)) (not_mem_erase _ _)
    rwa [insert_erase he]
  apply Pairing.leg he
  apply (((h₀.add (h₁.smul hb)).add (h₂.smul hc)).add h₃).congr
  filter_upwards [hj'] with i hi
  intro x _
  rw [hi,edge_duo,Tower.remainder,firstPage,bothPages]
  ring

theorem wide_law (hs : l.Readable J) (hp : l.Approx J) (U : Edges) :
    l.WideLaw J U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro A R S B P n d φ m hn H hw hm ρ
    by_cases hz : ∀ e ∈ B, l.ObservedZ J m e
    · rw [sub_eq_add_neg,add_comm]
      exact integral_pinned hs H.rs H.sa H.pins (H.tame.sub subset_union_left) hw
        (wide_noise hs H.sa H.active H.wide hz) ρ
    by_cases hn' : n = 0
    · subst n
      rw [Nat.cast_zero,sub_zero]
      exact integral_basic hs H.base H.sa H.pins H.active H.dis H.tame hw (hm.major hs) ρ
    push_neg at hz
    obtain ⟨e,he,he'⟩ := hz
    obtain ⟨hU,hl,hx⟩ := (hm e he).resolve_left he'
    obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (H.sound _ he)
    exact wide_step (ih _ (erase_ssubset hU)) hs hp hn (Nat.pos_of_ne_zero hn')
      H hw hm he hl hx ρ

end Cut
end Triadic.Fine
