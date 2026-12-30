import Triadic.Excess

/-! Closure, chronological explanations and the intermediate-size lemma. -/
noncomputable section
open Finset Relation
open scoped Classical
namespace Triadic

variable {V : Type} {A : Palette}

/-- A timestamped explanation for every ordinary pair. -/
structure Program (V : Type) (A : Palette) where
  rule : Edge V → Choice V
  time : Edge V → ℕ
  valid : ∀ e, e.card = 2 → Legal A e (rule e)
  earlier : ∀ e, e.card = 2 → ∀ f ∈ links e (rule e).1, time f < time e

def Propagates (A : Palette) (ω : Set (Trial V)) : Prop :=
  ∃ d : Program V A, ∀ e, e.card = 2 → (e,d.rule e) ∈ ω

/-- Usual least closure, presented as the union of its synchronous rounds. -/
def round (A : Palette) (ω : Set (Trial V)) : ℕ → Set (Edge V)
  | 0 => ∅
  | t+1 => {e | ∃ r, Legal A e r ∧ (e,r) ∈ ω ∧
      ∀ f ∈ links e r.1, f ∈ round A ω t}

theorem round_mono (A : Palette) (ω : Set (Trial V)) : Monotone (round A ω) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero => exact Set.empty_subset _
  | succ t ih =>
    rintro e ⟨r,hr,hw,hd⟩
    exact ⟨r,hr,hw,fun f hf => ih (hd f hf)⟩

theorem propagates_iff {ω : Set (Trial V)} :
    Propagates A ω ↔ ∀ e : Edge V, e.card = 2 → ∃ t, e ∈ round A ω t := by
  constructor
  · rintro ⟨d,hd⟩
    have H (t : ℕ) : ∀ e : Edge V, e.card = 2 → d.time e < t → e ∈ round A ω t := by
      induction t with
      | zero => intros; omega
      | succ t ih =>
        intro e he ht
        exact ⟨_,d.valid e he,hd e he,fun f hf =>
          ih f (links_size (d.valid e he).2.1 hf)
            (lt_of_lt_of_le (d.earlier e he f hf) (Nat.le_of_lt_succ ht))⟩
    exact fun e he => ⟨_, H _ e he (Nat.lt_succ_self _)⟩
  · intro h
    let t : Edge V → ℕ := fun e => if he : e.card = 2 then Nat.find (h e he) else 0
    have aux : ∀ e : Edge V, ∃ r, e.card = 2 → Legal A e r ∧ (e,r) ∈ ω ∧
        ∀ f ∈ links e r.1, t f < t e := by
      intro e
      by_cases he : e.card = 2
      · have ht : e ∈ round A ω (t e) := by
          simp only [t,dif_pos he]; exact Nat.find_spec (h e he)
        cases q : t e with
        | zero => rw [q] at ht; exact False.elim ht
        | succ u =>
          rw [q] at ht
          obtain ⟨r,hr,hω,hf⟩ := ht
          refine ⟨r,fun _ => ⟨hr,hω,fun f hm => ?_⟩⟩
          have hc := links_size hr.2.1 hm
          rw [show t f = Nat.find (h f hc) from dif_pos hc]
          exact Nat.lt_succ_of_le (Nat.find_min' (h f hc) (hf f hm))
      · exact ⟨(∅,0),fun h' => False.elim (he h')⟩
    choose r hr using aux
    exact ⟨⟨r,t,fun e he => (hr e he).1,fun e he => (hr e he).2.2⟩,
      fun e he => (hr e he).2.1⟩

namespace Program
variable [Fintype V] (d : Program V A)

def depends (e f : Edge V) := f ∈ links e (d.rule e).1

def reach (e : Edge V) : Graph V :=
  (allPairs V).filter (ReflTransGen d.depends e)

theorem root_mem {e : Edge V} (he : e.card = 2) : e ∈ d.reach e :=
  mem_filter.mpr ⟨mem_allPairs.mpr he,.refl⟩

theorem derives (e : Edge V) : Derives (d.reach e) (fun f => (d.rule f).1) d.time := by
  have hs : Sound (d.reach e) := fun _ hf => mem_allPairs.mp (mem_filter.mp hf).1
  refine ⟨hs,fun f hf => (d.valid f (hs f hf)).2.1,?_⟩
  intro f hf g hg
  have hh := hs f hf
  exact ⟨mem_filter.mpr ⟨mem_allPairs.mpr (links_size (d.valid f hh).2.1 hg),
    (mem_filter.mp hf).2.tail hg⟩, d.earlier f hh g hg⟩

theorem reach_minimal {e : Edge V} {G : Graph V} (he : e ∈ G)
    (hc : ∀ f ∈ G, ∀ g ∈ links f (d.rule f).1, g ∈ G) : d.reach e ⊆ G := by
  intro f hf
  have h := (mem_filter.mp hf).2
  clear hf
  induction h with
  | refl => exact he
  | tail _ hh ih => exact hc _ ih _ hh

theorem reach_sub (e : Edge V) : d.reach e ⊆
    insert e ((links e (d.rule e).1).biUnion d.reach) := by
  intro f hf
  obtain ⟨hp,ht⟩ := mem_filter.mp hf
  rcases ht.cases_head with h|⟨u,hu,hr⟩
  · exact mem_insert.mpr (.inl h.symm)
  · exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hp,hr⟩⟩))

theorem intermediate_size {L : ℕ} (large : ∃ e ∈ allPairs V, L ≤ (d.reach e).card) :
    ∃ e ∈ allPairs V, L ≤ (d.reach e).card ∧ (d.reach e).card ≤ 1 + 2*A.k*L := by
  let B := (allPairs V).filter fun e => L ≤ (d.reach e).card
  have hb : B.Nonempty := by
    obtain ⟨e,he,hh⟩ := large
    exact ⟨e,mem_filter.mpr ⟨he,hh⟩⟩
  obtain ⟨e,he,hm⟩ := exists_min_image B d.time hb
  obtain ⟨hp,hl⟩ := mem_filter.mp he
  refine ⟨e,hp,hl,?_⟩
  have hc := mem_allPairs.mp hp
  have hr := d.valid e hc
  have hs : ∀ f ∈ links e (d.rule e).1, (d.reach f).card ≤ L := by
    intro f hf
    apply le_of_not_gt
    intro lt
    exact not_le_of_gt (d.earlier e hc f hf) (hm f
      (mem_filter.mpr ⟨mem_allPairs.mpr (links_size hr.2.1 hf),lt.le⟩))
  have hi := card_biUnion_le_card_mul _ d.reach L hs
  rw [links_card hr.2.1,hc] at hi
  have hh := hi.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hr.2.2.1))
  exact (card_le_card (d.reach_sub e)).trans ((card_insert_le _ _).trans
    (by rw [add_comm 1];exact Nat.add_le_add_right hh _))

end Program
end Triadic
