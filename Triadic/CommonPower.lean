import Triadic.Spine

/-! # Testing a density against powers of a common-neighbour count -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def shared (s : Tower) (j : ℕ → ℕ) (u v : ℕ) : Factor s :=
  fun i x => s.common i (j i) (x u) (x v)

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

variable {P : Edges → Prop} {d : ℤ} {b : Bool}

def Tests (l : Cut s) (J : ℕ → ℕ) (P : Edges → Prop) (u v : ℕ) (f : Edge ℕ)
    (φ : Factor s) :=
  ∀ {A B m}, Site A B u v f → P B → l.Raw J B m → l.Centre J m f → ∀ ρ,
    l.Pairing true (-4) A ∅ ρ (words B m) φ

def Stable (P : Edges → Prop) (u v : ℕ) :=
  ∀ {B a}, P B → Sound B → a ∉ pts B → u ≠ a → v ≠ a → P (B ∪ page u v a)

theorem Pairing.fill_page (hb : pts B ⊆ A) (hr : R ⊆ A) (ha : a ∉ A)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (hl : ∀ i, Local A (φ i))
    (h : l.Pairing b d (Insert.insert a A) R ρ (words (B ∪ page u v a)
      (writeOn m (page u v a) (s.edges j))) φ) :
    l.Pairing b d A R ρ (words B m)
      (fun i x => s.remaining A u v i (j i) x * φ i x) := by
  apply Rate.of_eq h
  filter_upwards with i
  rw [avgPins,avgPins]
  have he := fill_path (ρ := ρ i) hr ha hu hv ((word_local hb (m i)).mul (hl i)) (s.B i (j i))
  refine Eq.trans (mass_congr ?_) (he.trans (mass_congr ?_))
  · intro x _
    dsimp only [words,Tower.remaining];ring
  intro x _
  dsimp only [words]
  rw [write_page huv (touch hu ha) (fun h' => ha (hb h'))]
  dsimp only [Tower.edges];ring

theorem Tests.times (h : l.Tests J P u v f φ) (hs : l.Readable J) (hj : l.Below j J)
    (hp : Stable P u v)
    (hφ : ∀ {A B}, Site A B u v f → (∀ i, Local A (φ i)) ∧
      ∀ ρ, l.Controlled A ρ φ) :
    l.Tests J P u v f (fun i x => shared s j u v i x * φ i x) := by
  intro A B m H hP hm hf ρ
  obtain ⟨a,ha⟩ := A.exists_not_mem
  have ha' : a ∉ pts B := fun h' => ha (H.dom h')
  have hp' := hp hP H.ok.sound ha' (touch H.cu ha) (touch H.cv ha)
  have hnm : f ∉ page u v a := disjoint_left.mp (page_free ha') H.mem
  have h₀ := h (H.fresh ha) hp' (hm.join hj _) (hf.away hnm _) ρ
  have h₁ := Pairing.fill_page H.dom (empty_subset _) ha H.cu H.cv H.diff (hφ H).1 h₀
  let F := fun i (x : Map (s.V i)) r => strip (s.edges j) u v r i x * φ i x
  have h₂ : ∀ r ∈ A \ {u,v}, l.Pairing true (-4) A ∅ ρ (words B m) (fun i x => F i x r) := by
    intro r hr
    have hr' := (mem_sdiff.mp hr).1
    have hh := (hφ H).2 ρ
    have hg := hh.gate j {v,r}
    have h₃ := hm.either_gate hs H.dom (pair_in H.cu hr') hj hg
    simp only [F,s.strip_gate,mul_assoc]
    apply h₃
    intro he k hk
    apply (hm.update hk {u,r}).either_gate hs H.dom (pair_in H.cv hr') hj hh
    intro he' k' hk'
    have hn := H.avoids he he'
    exact h H hP ((hm.update hk _).update hk' _)
      ((hf.away (by simpa using hn.1) _).away (by simpa using hn.2) _) ρ
  apply (h₁.add (Pairing.sum (F := F) h₂)).congr
  filter_upwards with i
  intro x hx
  rw [shared,s.remaining_eq hx H.cu H.cv,add_mul,sum_mul]
  rfl

theorem Tests.power (h : l.Tests J P u v f (fun _ _ => 1)) (hs : l.Readable J)
    (hj : l.Below j J) (hp : Stable P u v) (r : ℕ) :
    l.Tests J P u v f (fun i x => (shared s j u v i x)^r) := by
  induction r with
  | zero => simp only [pow_zero];exact h
  | succ r ih =>
    simp only [pow_succ']
    apply Tests.times ih hs hj hp
    intro A B H
    refine ⟨fun i => Local.eval H.cu H.cv (fun x y => s.common i (j i) x y ^ r),?_⟩
    intro ρ x hx
    exact (hs.common_rate (x := fun i => x i u) (y := fun i => x i v)
      hj (pin_ne hx H.cu H.cv H.diff)).pow r

end Cut
end Triadic.Fine
