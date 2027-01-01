import Triadic.SignedMeasure

/-! # Assigning edges to free endpoints -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Names
open Corners
variable {A R S : SetOf} {B D : Edges} {w : Edge ℕ → ℕ}
  {a b c : ℕ} {e : Edge ℕ}

structure Charged (R : SetOf) (B : Edges) (w : Edge ℕ → ℕ) : Prop where
  edge : ∀ e ∈ B, w e ∈ e
  free : ∀ e ∈ B, w e ∉ R
  cap : ∀ a, freq B w a ≤ 2

def Can (R : SetOf) (B : Edges) := ∃ w, Charged R B w
def Tame (R : SetOf) (B : Edges) := R = ∅ ∨ Can R B

structure Slack (R : SetOf) (B : Edges) : Prop where
  can : Can R B
  spare : ∀ a ∉ R, ∃ w, Charged R B w ∧ freq B w a ≤ 1

theorem freq_eq (B : Edges) (w : Edge ℕ → ℕ) (a : ℕ) :
    freq B w a = (B.filter fun e => w e = a).card := by
  unfold freq
  congr 2

theorem freq_mono (h : D ⊆ B) (w : Edge ℕ → ℕ) (a : ℕ) :
    freq D w a ≤ freq B w a := by
  rw [freq_eq,freq_eq];exact card_le_card (filter_subset_filter _ h)

theorem freq_none (h : Charged R B w) (ha : a ∉ pts B) : freq B w a = 0 := by
  rw [freq_eq]
  refine card_eq_zero.mpr (eq_empty_iff_forall_not_mem.mpr ?_)
  intro e he
  obtain ⟨he,he'⟩ := mem_filter.mp he
  exact ha (he' ▸ pts_edge he (h.edge e he))

theorem Charged.sub (h : Charged R B w) (hd : D ⊆ B) : Charged R D w :=
  ⟨fun _ he => h.edge _ (hd he),fun _ he => h.free _ (hd he),
    fun a => (freq_mono hd w a).trans (h.cap a)⟩

theorem Can.sub (h : Can R B) (hd : D ⊆ B) : Can R D :=
  ⟨h.choose,h.choose_spec.sub hd⟩
theorem Tame.sub (h : Tame R B) (hd : D ⊆ B) : Tame R D :=
  h.imp_right fun h => h.sub hd
theorem Slack.sub (h : Slack R B) (hd : D ⊆ B) : Slack R D := by
  refine ⟨h.can.sub hd,?_⟩
  intro a ha
  obtain ⟨w,hw,hs⟩ := h.spare a ha
  exact ⟨w,hw.sub hd,(freq_mono hd _ _).trans hs⟩

theorem Charged.orient (h : Charged R B w) :
    Orientation (pts B \ R) B B w :=
  ⟨Subset.rfl,fun e he => mem_sdiff.mpr ⟨pts_edge he (h.edge e he),h.free e he⟩,
    h.edge,fun a _ => h.cap a⟩

theorem charged_count (h : Charged R B w) :
    ∑ a ∈ pts B \ R, freq B w a = B.card := by
  have he := sum_fiberwise_of_maps_to h.orient.atFree (fun _ => (1:ℕ))
  simpa [freq_eq] using he

theorem Can.size (h : Can R B) : B.card ≤ 2*(pts B \ R).card := by
  obtain ⟨w,hw⟩ := h
  rw [← charged_count hw]
  exact (sum_le_sum fun a (_ : a ∈ pts B \ R) => hw.cap a).trans (by simp [mul_comm])

theorem Slack.size (h : Slack R B) (hb : B.Nonempty) : B.card < 2*(pts B \ R).card := by
  obtain ⟨w,hw⟩ := h.can
  obtain ⟨e,he⟩ := hb
  obtain ⟨v,hv,ha⟩ := h.spare (w e) (hw.free e he)
  rw [← charged_count hv]
  exact (sum_lt_sum (g := fun _ => 2) (fun a _ => hv.cap a)
    ⟨w e,hw.orient.atFree e he,Nat.lt_succ_of_le ha⟩).trans_le (by simp [mul_comm])

theorem empty_slack (R : SetOf) : Slack R ∅ := by
  have h : Charged R ∅ (fun _ => 0) := ⟨by simp,by simp,by simp [freq]⟩
  exact ⟨⟨_,h⟩,fun _ _ => ⟨_,h,by simp [freq]⟩⟩

theorem Charged.more (h : Charged R B w) (he : e ∉ B) (ha : a ∈ e)
    (hr : a ∉ R) (hf : freq B w a ≤ 1) :
    ∃ v, Charged R (insert e B) v ∧
      ∀ b, freq (insert e B) v b = freq B w b + if a = b then 1 else 0 := by
  let v := Function.update w e a
  have hh : v e = a := Function.update_self _ _ _
  have hu (f) (hf : f ∈ B) : v f = w f := Function.update_of_ne (ne_of_mem_of_not_mem hf he) _ _
  have ht (b) : freq (insert e B) v b = freq B w b + if a = b then 1 else 0 := by
    have hx : B.filter (fun f => v f = b) = B.filter fun f => w f = b :=
      filter_congr fun f h => by rw [hu f h]
    rw [freq_eq,freq_eq,filter_insert,hh,hx]
    split
    · rw [card_insert_of_not_mem (fun hx => he (mem_filter.mp hx).1)]
    rw [add_zero]
  refine ⟨v,⟨?_,?_,?_⟩,ht⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · rwa [hh]
    rw [hu f hf];exact h.edge f hf
  · intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · rwa [hh]
    rw [hu f hf];exact h.free f hf
  intro b
  rw [ht]
  split
  · subst b;omega
  rw [add_zero];exact h.cap b

theorem Slack.add (h : Slack R B) (ha : a ∈ e) (hr : a ∉ R) : Can R (insert e B) := by
  by_cases he : e ∈ B
  · rw [insert_eq_of_mem he];exact h.can
  obtain ⟨w,hw,hf⟩ := h.spare a hr
  obtain ⟨v,hv,_⟩ := hw.more he ha hr hf
  exact ⟨v,hv⟩

end Triadic.Names
