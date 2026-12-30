import Triadic.Hubs

/-!
# One trial per newly opened book
A state is a pair of consecutive edge sets. Empty ordinary page sets
are the only possible witnesses in the first round.
-/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} {k : ℕ}

def Book.ready (b : Book V k) (G : Set (Edge V)) :=
  ∀ x ∈ b.val.1, ∀ w ∈ b.val.2.1, ({x,w} : Edge V) ∈ G

def opening (S : Finset (Book V k)) (t : ℕ) (P G : Set (Edge V)) :=
  {e : Edge V | e ∉ G ∧ ∃ b ∈ S, b.val.1 = e ∧ b.ready G ∧ (t = 0 ∨ ¬b.ready P)}

def stages (S : Finset (Book V k)) : ℕ → Set (Edge V) × Set (Edge V)
  | 0 => (∅,∅)
  | t+1 =>
    let PG := stages S t
    (PG.2, PG.2 ∪ opening S t PG.1 PG.2)

def completes (S : Finset (Book V k)) :=
  ∀ e : Edge V, e.card = 2 → ∃ t, e ∈ (stages S t).2

theorem book_round (hk : 1 ≤ k) (S : Finset (Book V k)) (t : ℕ) (e : Edge V) :
    e ∈ round (full k hk) (↑(S.image Book.code)) (t+1) ↔
      ∃ b ∈ S, b.val.1 = e ∧ b.ready (round (full k hk) (↑(S.image Book.code)) t) := by
  constructor
  · rintro ⟨r,_,h,hpre⟩
    obtain ⟨b,hb,he⟩ := mem_image.mp h
    have hw : b.val.2.1 = r.1 := congrArg (fun i : Trial V => i.2.1) he
    have hs : b.val.1 = e := congrArg Prod.fst he
    refine ⟨b,hb,hs,?_⟩
    intro x hx w hw'
    exact hpre _ (mem_links.mpr ⟨x,hs ▸ hx,w,hw ▸ hw',rfl⟩)
  · rintro ⟨b,hb,rfl,hpre⟩
    refine ⟨b.code.2,b.code_legal hk,mem_image_of_mem _ hb,?_⟩
    intro f hf
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
    exact hpre x hx w hw

theorem stages_eq (hk : 1 ≤ k) (S : Finset (Book V k)) (t : ℕ) :
    stages S t = (round (full k hk) ↑(S.image Book.code) (t-1),
      round (full k hk) ↑(S.image Book.code) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stages,ih,Nat.add_sub_cancel]
    refine Prod.ext rfl ?_
    dsimp only
    ext e
    rw [Set.mem_union]
    constructor
    · rintro (he|⟨_,b,hb,hs,hpre,_⟩)
      · exact round_mono _ _ (Nat.le_succ t) he
      · exact (book_round hk S t e).mpr ⟨b,hb,hs,hpre⟩
    · intro he
      by_cases h : e ∈ round (full k hk) ↑(S.image Book.code) t
      · exact Or.inl h
      obtain ⟨b,hb,hs,hpre⟩ := (book_round hk S t e).mp he
      refine Or.inr ⟨h,b,hb,hs,hpre,?_⟩
      cases t with
      | zero => exact Or.inl rfl
      | succ t =>
        exact Or.inr fun hprev => h ((book_round hk S t e).mpr ⟨b,hb,hs,hprev⟩)

theorem completes_iff (hk : 1 ≤ k) (S : Finset (Book V k)) :
    completes S ↔ Propagates (V := V) (full k hk) ↑(S.image Book.code) := by
  simp only [completes,stages_eq hk,propagates_iff]

/-- Direct Bernoulli experiment on the finite set of actual books. -/
def bookProbability (V : Type) [Fintype V] (k : ℕ) (p : ℝ) :=
  avg (univ : Finset (Book V k)) p (fun S => flag (completes S))

theorem book_probability_eq (V : Type) [Fintype V] (hk : 1 ≤ k) (p : ℝ) :
    bookProbability V k p = probability V (full k hk) p := by
  let f := fun S : Cert V => flag (Propagates (V := V) (full k hk) ↑S)
  have h := avg_image Book.code Book.code_inj (univ : Finset (Book V k)) p f
  rw [Book.code_image hk] at h
  unfold probability
  rw [← avg_flag]
  simp only [bookProbability,completes_iff hk]
  exact h.symm

def bookChance (k : ℕ) (c : ℝ) (n : ℕ) := bookProbability (Fin (n-k)) k (c/Real.sqrt n)

theorem book_chance_eq (hk : 1 ≤ k) (c : ℝ) : bookChance k c = chance (full k hk) c := by
  funext n
  exact book_probability_eq _ hk _

/-- Two-sided limit for the open-book process with k universal vertices,
n−k ordinary vertices and an independent trial for each (spine, page set). -/
theorem book_threshold (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    let a := (full k (by omega)).profile.critical
    (c < a → Tendsto (bookChance k c) atTop (𝓝 0)) ∧
    (a < c → Tendsto (bookChance k c) atTop (𝓝 1)) := by
  rw [book_chance_eq (show 1 ≤ k by omega)]
  exact ⟨(full_threshold hk).2.1 c hc,(full_threshold hk).2.2 c⟩

theorem book_r4_two_fifths : Tendsto (bookChance 2 (2/5)) atTop (𝓝 1) := by
  rw [book_chance_eq (by decide : 1 ≤ 2)]
  exact r4_at_two_fifths

end Triadic
