import Triadic.StripWeight

noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names

def WideLaw {s : Tower} (l : Cut s) (J : ℕ → ℕ) (U : Edges) :=
  ∀ {A R S B P n d φ m}, n ≤ 7 → Support A R S B P n → l.Weight J S P d φ →
    l.Coloured J B U m → ∀ ρ, l.O (d-(n:ℤ)) (integral A R B ρ φ m)

variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R S : SetOf} {B P U D : Edges}
  {n u v a : ℕ} {d : ℤ} {φ ψ : Factor s} {m : Ink s} {e f : Edge ℕ}

theorem WideLaw.absorb (h : l.WideLaw J (U.erase e)) (hs : l.Readable J) (hn : n ≤ 7)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ)
    (hm : l.Coloured J B U m) (hc : Absorb B S e) (ρ : Pins s) :
    l.O (d-(n:ℤ)) (integral A R B ρ φ m) := by
  obtain ⟨D,hd,he,hc⟩ := hc
  have ha := H.absorb hd hc
  have h₁ := hw.widen H.pins (show S ⊆ S ∪ pts D from subset_union_left)
  have h₂ : l.Weight J (S ∪ pts D) D 0 (fun i => word D (m i)) :=
    Weight.word subset_union_right ((hm.major hs).mono fun _ hi e he => hi e (hd he))
  have h₃ := h hn ha (h₁.mul h₂ (H.dis.mono_right hd))
    (hm.sub sdiff_subset (by simp [he])) ρ
  rw [add_zero] at h₃
  refine h₃.of_eq (Eventually.of_forall fun i => mass_congr fun x _ => ?_)
  unfold mix
  dsimp only
  have hv : word B (m i) x = word D (m i) x * word (B \ D) (m i) x :=
    by unfold word;exact (prod_sdiff hd).symm.trans (mul_comm _ _)
  rw [hv,mul_assoc]

theorem WideLaw.error (h : l.WideLaw J (U.erase e)) (hn : n ≤ 7) (hn' : 0 < n)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : e ∈ B) (hr : l.Weight J (S ∪ e) {e} (-1) ψ) (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase e) m) ψ := by
  have hd : Disjoint P {e} := disjoint_singleton_right.mpr fun hp => disjoint_left.mp H.dis hp he
  have h₁ := ((hw.widen H.pins subset_union_left).mul hr hd)
  apply Pairing.move
  have hh := h (by omega) (H.error he hn') h₁ (hm.sub (erase_subset _ _) (not_mem_erase _ _)) ρ
  exact hh.up (by omega)

theorem wide_old (h : l.WideLaw J (U.erase {u,v})) (hs : l.Readable J) (hn : n ≤ 7)
    (H : Support A R S B P n) (hw : l.Weight J S P d φ) (hm : l.Coloured J B U m)
    (he : ({u,v} : Edge ℕ) ∈ B) (ha : a ∈ A) (hf : f ∈ page u v a)
    (ho : OpenEdge R (P ∪ B) f) (hr : l.Weight J (S ∪ {u,v,a}) {f} (-4) ψ)
    (ρ : Pins s) :
    l.Pairing true (d-(n:ℤ)) A R ρ (mix φ (B.erase {u,v}) m) ψ := by
  have hP : f ∉ P := fun hp => ho.1 (mem_union_left _ hp)
  have hB : f ∉ B := fun hb => ho.1 (mem_union_right _ hb)
  have h₁ := (hw.widen H.pins subset_union_left).mul hr (disjoint_singleton_right.mpr hP)
  have h₂ := hm.sub (erase_subset _ _) (not_mem_erase ({u,v} : Edge ℕ) B)
  apply Pairing.move
  by_cases ht : n ≤ 4
  · have hab : S ∪ ({u,v,a} : SetOf) ⊆ A :=
      union_subset H.sa (insert_subset (H.left he) (pair_in (H.right he) ha))
    have hp : pts (P ∪ {f}) ⊆ S ∪ ({u,v,a} : SetOf) := by
      rw [on_union,show pts {f} = f by ext;simp]
      exact union_subset_union H.pins (in_page hf)
    have h₃ : Disjoint (P ∪ {f}) (B.erase {u,v}) :=
      (disjoint_union_left.mpr ⟨H.dis,disjoint_singleton_left.mpr hB⟩).mono_right
        (erase_subset _ _)
    exact (integral_basic hs H.base hab hp ((pts_mono (erase_subset _ _)).trans H.active)
      h₃ (H.one_chord _ ho) h₁ (h₂.major hs) ρ).up (by omega)
  exact (h (by omega) (H.old he ha hf ho (by omega)) h₁ h₂ ρ).up (by omega)

end Triadic.Fine.Cut
