import Triadic.FreshPairing

/-! # Single edges incident to one of two roots -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

abbrev baseThree : SetOf := {2,0,1}
abbrev bothRoots : SetOf := {0,1}
abbrev legEdge (u : ℕ) : Edges := {{u,2}}

theorem leg_class {u : ℕ} (hu : u ∈ bothRoots) : Class bothRoots (legEdge u) 1 := by
  have h : u ≠ 2 := ne_of_mem_of_not_mem hu (by decide)
  have hh : Can bothRoots (legEdge u) :=
    (empty_slack _).add (by simp : 2 ∈ ({u,2} : Edge ℕ)) (by decide)
  apply Class.rooted_one
  · simp [Sound,legEdge,card_pair h]
  refine ⟨hh,fun a _ => ?_⟩
  obtain ⟨w,hw⟩ := hh
  exact ⟨w,hw,by rw [freq_eq];exact (card_filter_le _ _).trans (card_singleton _).le⟩

theorem leg_flat {u : ℕ} (hu : u ∈ bothRoots) : Flat (legEdge u) := by
  have h : u ≠ 2 := ne_of_mem_of_not_mem hu (by decide)
  intro e he
  obtain rfl := mem_singleton.mp he
  refine loose_pair ?_
  intro a ha ha'
  have := endpoints_cases (mem_singleton.mp ha)
  have := endpoints_cases (mem_singleton.mp ha')
  omega

theorem leg_page {u v : ℕ} (hu : u ∈ bothRoots) (hv : v ∈ bothRoots) (hne : u ≠ v) :
    NewPage baseThree bothRoots (legEdge v) u 2 1 := by
  refine ⟨by decide,?_,mem_insert_of_mem hu,by decide,ne_of_mem_of_not_mem hu (by decide),
    ?_,.inr (by decide),leg_class hv⟩
  · intro a ha
    obtain ⟨e,he,ha⟩ := mem_pts.mp ha
    obtain rfl := mem_singleton.mp he
    exact pair_in (mem_insert_of_mem hv) (by decide : 2 ∈ baseThree) ha
  · intro he
    have := endpoints_cases (mem_singleton.mp he)
    omega

theorem Tower.Z_zero (s : Tower) (i : ℕ) (e : Edge (s.V i)) : s.Z i 0 e = 0 := by
  rw [Z,(s.data i).run.noise_zero,mul_zero]

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R : SetOf}
  {D : Edges} {m : Ink s} {u v : ℕ}

theorem leg_X (l : Cut s) (J : ℕ → ℕ) (hu : u ∈ bothRoots) :
    l.Mixed J (legEdge u) (fun i _ => s.X i (J i)) :=
  fun _ he => .inr ⟨he,leg_flat hu _ he,J,Below.refl,Eventually.of_forall fun _ => rfl⟩

theorem leg_Z (l : Cut s) (J : ℕ → ℕ) (u : ℕ) :
    l.Mixed J (legEdge u) (fun i _ => s.Z i (J i)) :=
  fun _ _ => .inl ⟨J,Below.refl,Eventually.of_forall fun _ => rfl⟩

theorem Counts.pair_diff (hc : l.Counts J R 1 true (-2)) (hs : l.Readable J)
    (hb : l.SmallBias J (-2)) (p : NewPage A R D u v 1) (hm : l.Mixed J D m)
    (ρ : Pins s) (ht : Tame R (insert {u,v} D))
    (he : ∀ᶠ i in l.L, ∀ k ≤ J i, ∀ x ∈ pinned A R (ρ i), s.common i k (x u) (x v) =
        s.remaining A u v i k x) :
    l.Pairing true (-2) A R ρ (words D m) (fun i x =>
      s.X i (J i) (duo (x u) (x v)) - s.Z i (J i) (duo (x u) (x v))) := by
  rcases l.cases (fun i => J i = 0) with h|h
  · apply Rate.zero.of_eq
    filter_upwards [h] with i hi
    simp [avgPins,hi,s.X_zero,s.Z_zero,Names.mass]
  let k := fun i => J i-1
  have hk : ∀ᶠ i in l.L, k i+1 = J i := h.mono fun _ hi => Nat.sub_add_cancel (by omega)
  have hj : l.Below (fun i => k i+1) J := hk.mono fun _ hi => hi.le
  have h₁ := empty_old hs p hm hj ρ ht ((he.and hj.prev).mono fun i hi => hi.1 _ hi.2)
  have h₂ : l.Pairing true (-2) A R ρ (words D m) (fun i _ => s.bias i (k i)) :=
    pair_direct hs p.roots p.dom p.ok.tame (hm.major hs) (fun _ _ => hb k hj)
  apply (((h₁.up (by decide)).add h₂).add (hc.fresh hs p hm hj.prev ρ)).congr
  filter_upwards [hk] with i hi
  intro x _
  rw [Tower.rawGap,hi,edge_duo,sub_add_cancel,sub_add_cancel]

end Cut
end Triadic.Fine
