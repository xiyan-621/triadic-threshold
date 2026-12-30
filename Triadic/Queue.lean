import Triadic.Program
import Triadic.LinearExcess
import Triadic.Weights

/-! A finite union bound using exploration-prefix masses. The sample space
is arbitrary; only the specified cylinder probabilities are needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic

variable {V Ω : Type} [Fintype V] {A : Palette}

structure Limits (A : Palette) (n s : ℕ) (b z τ : ℝ) : Prop where
  hn : 0 < n
  hb : 0 < b
  hz : 0 < z
  ht : 0 < τ
  gap : b * A.profile.F A.profile.root ≤ z
  budget : (2:ℝ) * s * τ + z^2 ≤ A.profile.root^2
  cover : ∀ H d : ℕ, d ≤ 2*H^2 → d ≤ A.k*s → d ≤ (A.k+4)*H → (z/Real.sqrt n)^H ≤ τ^d

def capital (n : ℕ) (b z τ : ℝ) (t f d : ℕ) :=
  (b/z)^t * (z^2/n)^f * τ^d

variable {n s : ℕ} {b z τ c : ℝ}

theorem terminal (h : Limits A n s b z τ) (hc : 0 ≤ c) {f d H : ℕ}
    (hs : s = 1+2*f+H) (hd : d ≤ 2*H^2) (hd' : d ≤ A.k*s)
    (hl : d ≤ (A.k+4)*H) :
    (c / Real.sqrt n)^s ≤ z/Real.sqrt n * (c/b)^s * capital n b z τ s f d := by
  have hz := h.hz
  have hb := h.hb
  have hn := h.hn
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have h1 : (z/Real.sqrt n)^2 = z^2/n := by rw [div_pow,Real.sq_sqrt hn']
  have h2 : (c/Real.sqrt n)^s = ((c/b)*(b/z))^s * (z/Real.sqrt n)^s := by
    rw [← mul_pow]; congr 1; field_simp
  calc
    _ = (c/b)^s * (b/z)^s * ((z/Real.sqrt n) * (z^2/n)^f * (z/Real.sqrt n)^H) := by
      rw [h2, mul_pow, ← h1, ← pow_mul, ← pow_succ', show 2*f+1=1+2*f by omega,
        ← pow_add, ← hs]
    _ ≤ (c/b)^s * (b/z)^s * ((z/Real.sqrt n) * (z^2/n)^f * τ^d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cover H d hd hd' hl)
        (by positivity)) (by positivity)
    _ = _ := by unfold capital; ring

/-- Requested single-choice cylinder bound. A distinct spine is a distinct
random coordinate, even when two witnesses use the same vertex set. -/
def Cylinders (A : Palette) (p : ℝ) (w : Ω → ℝ) (live : Ω → Set (Trial V)) :=
  ∀ (S : Finset Ω) (G : Graph V) (a : Edge V → Choice V),
    (∀ e ∈ G, Legal A e (a e)) →
    (∀ i ∈ S, ∀ e ∈ G, (e,a e) ∈ live i) →
    (∑ i ∈ S, w i) ≤ p ^ G.card

/-- All outcomes in a block agree on the choices of processed spines.
d is the number of old pages, so f+d is the number of pages read so far. -/
structure Prefix (D : Ω → Program V A) (live : Ω → Set (Trial V)) (e₀ : Edge V)
    (s : ℕ) (S : Finset Ω) (G P : Graph V) (a : Edge V → Choice V) (f d : ℕ) : Prop where
  order : ∃ b, Birth e₀ G b
  sub : P ⊆ G
  endSize : ∀ i ∈ S, ((D i).reach e₀).card = s
  seen : ∀ i ∈ S, G ⊆ (D i).reach e₀
  same : ∀ i ∈ S, ∀ e ∈ P, (D i).rule e = a e
  active : ∀ i ∈ S, ∀ e, e.card = 2 → (e,(D i).rule e) ∈ live i
  expanded : ∀ e ∈ P, links e (a e).1 ⊆ G
  fresh : (pts G \ e₀).card = f
  pages : (∑ e ∈ P, (a e).1.card) = f+d

namespace Prefix
variable {D : Ω → Program V A} {live : Ω → Set (Trial V)} {e₀ : Edge V}
 {S : Finset Ω} {G P : Graph V} {a : Edge V → Choice V} {f d : ℕ}

theorem finish (pref : Prefix D live e₀ s S G G a f d)
    (h : Limits A n s b z τ) (hc : 0 ≤ c) {w : Ω → ℝ}
    (cyl : Cylinders A (c/Real.sqrt n) w live) (hS : S.Nonempty) :
    (∑ i ∈ S, w i) ≤ z/Real.sqrt n * (c/b)^s * capital n b z τ G.card f d := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨u,hu⟩ := pref.order
  have hg : G = (D i).reach e₀ := by
    apply Subset.antisymm (pref.seen i hi)
    apply Program.reach_minimal _ hu.root
    intro e he g hge
    rw [pref.same i hi e he] at hge
    exact pref.expanded e he hge
  have hs : G.card = s := hg ▸ pref.endSize i hi
  have H : Derives G (fun e => (a e).1) (D i).time := by
    have HH := (D i).derives e₀
    rw [← hg] at HH
    refine ⟨HH.size,?_,?_⟩
    · intro e he
      rw [← pref.same i hi e he]
      exact HH.disj e he
    · intro e he
      rw [← pref.same i hi e he]
      exact HH.prev e he
  have hl : ∀ e ∈ G, Legal A e (a e) := by
    intro e he
    rw [← pref.same i hi e he]
    exact (D i).valid e (H.size e he)
  apply le_trans (cyl S G a hl (by
    intro j hj e he
    rw [← pref.same j hj e he]
    exact pref.active j hj e (H.size e he)))
  obtain ⟨q,hq,hd⟩ := hu.excess H
  obtain ⟨q',hq',hlin⟩ := hu.linear_excess H (k := A.k)
    (fun e he => (hl e he).2.2.1)
  have eq : q' = q := by omega
  rw [eq,pref.pages,pref.fresh] at hlin
  have hd' := sum_le_card_nsmul G (fun e => (a e).1.card) A.k
    (fun e he => (hl e he).2.2.1)
  rw [pref.pages,pref.fresh] at hd
  rw [pref.fresh,hs] at hq
  rw [pref.pages,smul_eq_mul,hs,mul_comm] at hd'
  rw [hs]
  exact terminal h hc hq (by omega) (by omega) (by omega)

theorem extend (pref : Prefix D live e₀ s S G P a f d)
    {e : Edge V} (he : e ∈ G) (hn : e ∉ P)
    {r : Choice V} (hr : Legal A e r) :
    Prefix D live e₀ s (S.filter (fun i => (D i).rule e = r))
      (G ∪ links e r.1) (insert e P) (Function.update a e r)
      (f + (r.1 \ pts G).card) (d + (r.1 ∩ pts G).card) := by
  obtain ⟨t,ht⟩ := pref.order
  refine ⟨ht.grow he hr.1 _,insert_subset (mem_union_left _ he)
    (pref.sub.trans subset_union_left), fun i hi => pref.endSize i (mem_filter.mp hi).1,
    ?_,?_,fun i hi => pref.active i (mem_filter.mp hi).1,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    apply union_subset (pref.seen i hi)
    intro u hu
    rw [← hi'] at hu
    exact (((D i).derives e₀).prev e (pref.seen i hi he) u hu).1
  · intro i hi y hy
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    rcases mem_insert.mp hy with rfl|hy
    · simpa using hi'
    · have hne : y ≠ e := fun h => hn (h ▸ hy)
      rw [Function.update_of_ne hne]
      exact pref.same i hi y hy
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · rw [Function.update_self]
      exact subset_union_right
    · have hne : y ≠ e := fun h => hn (h ▸ hy)
      rw [Function.update_of_ne hne]
      exact (pref.expanded y hy).trans subset_union_left
  · rw [links_pts he hr.1,card_sdiff ((pts_edge ht.root).trans subset_union_left)]
    have h1 := pref.fresh
    rw [card_sdiff (pts_edge ht.root)] at h1
    have h2 := card_sdiff_add_card r.1 (pts G)
    have h3 := card_le_card (pts_edge ht.root)
    rw [union_comm]
    omega
  · rw [sum_insert hn,Function.update_self]
    have h' : ∑ y ∈ P, ((Function.update a e r) y).1.card = ∑ y ∈ P, (a y).1.card :=
      sum_congr rfl fun y hy => by
        rw [Function.update_of_ne (show y ≠ e from fun h => hn (h ▸ hy))]
    rw [h',pref.pages]
    have := card_sdiff_add_card_inter r.1 (pts G)
    omega

theorem bound (pref : Prefix D live e₀ s S G P a f d)
    (h : Limits A n s b z τ) (hc : 0 ≤ c) {w : Ω → ℝ}
    (cyl : Cylinders A (c/Real.sqrt n) w live) (hv : Fintype.card V ≤ n) :
    (∑ i ∈ S, w i) ≤ z/Real.sqrt n * (c/b)^s * capital n b z τ P.card f d := by
  suffices ∀ t : ℕ, s ≤ P.card + t →
      (∑ i ∈ S, w i) ≤ z/Real.sqrt n * (c/b)^s * capital n b z τ P.card f d from
    this s (by omega)
  intro t
  induction t generalizing S G P a f d with
  | zero =>
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S
      have := h.hb
      have := h.hz
      have := h.ht
      rw [sum_empty]
      unfold capital
      intros; positivity
    intro hs
    obtain ⟨i,hi⟩ := hS
    have hle := (card_le_card (pref.seen i hi)).trans (pref.endSize i hi).le
    have hp := eq_of_subset_of_card_le pref.sub (by omega)
    subst P
    exact pref.finish h hc cyl ⟨i,hi⟩
  | succ t ih =>
    intro hs
    have hb := h.hb
    have hz := h.hz
    have ht := h.ht
    rcases S.eq_empty_or_nonempty with hS|hS
    · subst S; rw [sum_empty]; unfold capital; positivity
    by_cases hgp : G ⊆ P
    · have heq := Subset.antisymm pref.sub hgp
      subst P
      exact pref.finish h hc cyl hS
    obtain ⟨e,he,hn⟩ := not_subset.mp hgp
    obtain ⟨i,hi⟩ := hS
    have ec := ((D i).derives e₀).size _ (pref.seen i hi he)
    have mem : ∀ j ∈ S, (D j).rule e ∈ menu A e univ :=
      fun j _ => (mem_menu ec).mpr ⟨(D j).valid e ec,subset_univ _⟩
    have q : (pts G).card ≤ 2*s := by
      have hsize := card_biUnion_le_card_mul G id 2
        (fun y hy => (((D i).derives e₀).size _ (pref.seen i hi hy)).le)
      have hle := (card_le_card (pref.seen i hi)).trans (pref.endSize i hi).le
      exact hsize.trans (by rw [mul_comm]; omega)
    have bud : (pts G).card * τ + z^2 ≤ A.profile.root^2 := by
      apply le_trans _ h.budget
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) ht.le
    let C := z/Real.sqrt n * (c/b)^s * capital n b z τ P.card f d
    have hC : 0 ≤ C := by unfold C capital; positivity
    rw [← sum_fiberwise_of_maps_to (g := fun j => (D j).rule e) mem]
    calc
      _ ≤ ∑ r ∈ menu A e univ, C * stepMass n b z τ G r := by
        apply sum_le_sum
        intro r hr
        have hnext := pref.extend he hn ((mem_menu ec).mp hr).1
        apply le_trans (ih hnext (by rw [card_insert_of_not_mem hn];omega))
        rw [card_insert_of_not_mem hn,stepMass_split]
        unfold C capital
        rw [pow_succ,pow_add,pow_add]
        exact le_of_eq (by ring)
      _ ≤ C := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right hC (mass_le_one G e h.hn hv hb.le hz ht.le bud h.gap)

end Prefix


theorem fixed_size {D : Ω → Program V A} {live : Ω → Set (Trial V)} {e₀ : Edge V}
    (he : e₀.card = 2) {S : Finset Ω} (h : Limits A n s b z τ)
    (hc : 0 ≤ c) {w : Ω → ℝ} (cyl : Cylinders A (c/Real.sqrt n) w live)
    (hv : Fintype.card V ≤ n) (hs : ∀ i ∈ S, ((D i).reach e₀).card = s)
    (ha : ∀ i ∈ S, ∀ e, e.card = 2 → (e,(D i).rule e) ∈ live i) :
    (∑ i ∈ S, w i) ≤ z/Real.sqrt n * (c/b)^s := by
  have pref : Prefix D live e₀ s S {e₀} ∅ (fun _ => (∅,0)) 0 0 := by
    have h₀ : pts ({e₀} : Graph V) = e₀ := by ext; simp
    exact ⟨⟨_,birth_start he⟩,empty_subset _,hs,
      fun i _ => singleton_subset_iff.mpr ((D i).root_mem he),
      by simp,ha,by simp,by simp [h₀],by simp⟩
  simpa [capital] using pref.bound h hc cyl hv

end Triadic
