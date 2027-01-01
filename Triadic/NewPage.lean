import Triadic.Anchors

/-! # Charging paths through a fresh vertex -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Names
open Corners

def page (u v a : ℕ) : Edges := {{u,a},{v,a}}

variable {R A S : SetOf} {B D : Edges} {w : Edge ℕ → ℕ}
  {u v a b : ℕ} {e : Edge ℕ}

theorem page_symm (u v a : ℕ) : page u v a = page v u a :=
  Finset.pair_comm _ _

theorem touch (hu : u ∈ A) (ha : a ∉ A) : u ≠ a :=
  ne_of_mem_of_not_mem hu ha

theorem page_ne (huv : u ≠ v) (hua : u ≠ a) :
    ({u,a} : Edge ℕ) ≠ {v,a} := by
  intro h
  have hh : u ∈ ({v,a} : Edge ℕ) := h ▸ mem_insert_self _ _
  simp [huv,hua] at hh

theorem page_pts (u v a : ℕ) : pts (page u v a) = {u,v,a} := by
  ext i
  simp [page]
  tauto

theorem page_card (huv : u ≠ v) (hua : u ≠ a) : (page u v a).card = 2 :=
  card_pair (page_ne huv hua)

theorem page_free (ha : a ∉ pts B) : Disjoint B (page u v a) := by
  refine disjoint_left.mpr fun e he h => ha (pts_edge he ?_)
  simp [page] at h
  rcases h with rfl|rfl <;> simp

theorem no_incident (ha : a ∉ pts B) : ({u,a} : Edge ℕ) ∉ B :=
  fun h => ha (pts_edge h (by simp))

theorem page_sound (hua : u ≠ a) (hva : v ≠ a) : Sound (page u v a) := by
  simp [Sound,page,card_pair hua,card_pair hva]

theorem sound_join {B D : Edges} (h : Sound B) (g : Sound D) : Sound (B ∪ D) :=
  fun _ he => (mem_union.mp he).elim (h _) (g _)

theorem sound_sub (h : Sound B) (hd : D ⊆ B) : Sound D :=
  fun _ he => h _ (hd he)

theorem Charged.both (h : Charged R B w) (huv : u ≠ v) (hua : u ≠ a)
    (ha : a ∉ pts B) (har : a ∉ R) :
    ∃ w', Charged R (B ∪ page u v a) w' ∧
      ∀ b, freq (B ∪ page u v a) w' b = freq B w b + if a = b then 2 else 0 := by
  have he : ({v,a} : Edge ℕ) ∉ B := no_incident ha
  have hf : ({u,a} : Edge ℕ) ∉ insert {v,a} B :=
    fun hi => (mem_insert.mp hi).elim (page_ne huv hua) (no_incident ha)
  obtain ⟨z,hz,hf₁⟩ := h.more he (show a ∈ ({v,a} : Edge ℕ) by simp) har
    (by rw [freq_none h ha];decide)
  obtain ⟨y,hy,hf₂⟩ := hz.more hf (show a ∈ ({u,a} : Edge ℕ) by simp) har
    (by simp [hf₁,freq_none h ha])
  have hp : B ∪ page u v a = insert {u,a} (insert {v,a} B) := by
    ext i;simp [page];tauto
  rw [hp]
  exact ⟨y,hy,fun b => by rw [hf₂,hf₁];split <;> omega⟩

theorem Can.page_add (h : Can R B) (huv : u ≠ v) (hua : u ≠ a)
    (ha : a ∉ pts B) (har : a ∉ R) : Can R (B ∪ page u v a) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨_,hh,_⟩ := hw.both huv hua ha har
  exact ⟨_,hh⟩

theorem Slack.page_left (h : Slack R B) (huv : u ≠ v) (hua : u ≠ a)
    (ha : a ∉ pts B) (har : a ∉ R) (hu : u ∉ R) : Slack R (B ∪ page u v a) := by
  refine ⟨h.can.page_add huv hua ha har,?_⟩
  intro b hb
  by_cases he : a = b
  · subst b
    obtain ⟨w,hw,hw'⟩ := h.spare u hu
    have he : ({v,a} : Edge ℕ) ∉ B := no_incident ha
    have hf : ({u,a} : Edge ℕ) ∉ insert {v,a} B :=
      fun hi => (mem_insert.mp hi).elim (page_ne huv hua) (no_incident ha)
    obtain ⟨z,hz,hf₁⟩ := hw.more he (show a ∈ ({v,a} : Edge ℕ) by simp) har
      (by rw [freq_none hw ha];decide)
    obtain ⟨y,hy,hf₂⟩ := hz.more hf (mem_insert_self u _) hu
      (by simpa [hf₁,hua.symm] using hw')
    rw [show B ∪ page u v a = insert {u,a} (insert {v,a} B) by ext i;simp [page];tauto]
    exact ⟨y,hy,by simp [hf₂,hf₁,hua,freq_none hw ha]⟩
  obtain ⟨w,hw,hw'⟩ := h.spare b hb
  obtain ⟨v',hv',hf⟩ := hw.both huv hua ha har
  exact ⟨v',hv',by simpa only [hf,if_neg he,add_zero] using hw'⟩

theorem Slack.page_add (h : Slack R B) (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a)
    (ha : a ∉ pts B) (har : a ∉ R) (hu : u ∉ R ∨ v ∉ R) : Slack R (B ∪ page u v a) := by
  rcases hu with hu|hv
  · exact h.page_left huv hua ha har hu
  rw [page_symm]
  exact h.page_left huv.symm hva ha har hv

end Triadic.Names
