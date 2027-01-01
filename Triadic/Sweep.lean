import Triadic.AllowanceTest

/-! # Finishing a synchronous round while retaining strict room -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p : ℝ} {k : ℕ} {G : Graph V} {b : Plan V} {X : Tape V}

def Limited (A : Palette) (G : Graph V) (I : Cert V) :=
  ∀ i ∈ coords V A, i ∉ I → links i.1 i.2.1 ⊆ G

def Processed (A : Palette) (G : Graph V) (S I : Cert V) :=
  ¬ ∃ i ∈ I, eligible A (graph A S) i ∧ links i.1 i.2.1 ⊆ G

theorem Limited.next (h : Limited A G I) (hi : links i.1 i.2.1 ⊆ G) :
    Limited A G (I.erase i) := by
  intro j hj hn
  by_cases he : j = i
  · exact he.symm ▸ hi
  exact h j hj fun hj' => hn (mem_erase.mpr ⟨he,hj'⟩)

theorem Limited.sub (h : Limited A G I) (e : Edge V) :
    asked A I e ⊆ offered A G e := by
  intro j hj
  obtain ⟨ht,he⟩ := mem_filter.mp hj
  obtain ⟨hc,hn⟩ := mem_sdiff.mp ht
  exact mem_filter.mpr ⟨hc,he,h j hc hn⟩

theorem Processed.exact (h : Processed A G S I) (hg : G ⊆ graph A S)
    (hl : Limited A G I) {e : Edge V} (hn : e ∉ graph A S) :
    asked A I e = offered A G e := by
  refine Subset.antisymm (hl.sub _) ?_
  intro j hj
  obtain ⟨hc,he,hj⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,fun hm => h ⟨j,hm,⟨?_,?_,hj.trans hg⟩,hj⟩⟩,he⟩
  · exact mem_coords.mp hc
  · rwa [he]

theorem Processed.stalled (h : Processed A (graph A S) S I) :
    ¬ ∃ i ∈ I, eligible A (graph A S) i := by
  rintro ⟨i,hi,he⟩
  exact h ⟨i,hi,he,he.2.2⟩

theorem complete_sweep (hp : 0 ≤ p) (hp' : p < 1) (h : b.openRoom A p S I X)
    (hc : Current A p S I X k) (hl : Limited A G I) :
    ∃ T J Y, graph A S ⊆ graph A T ∧ b.openRoom A p T J Y ∧
      Current A p T J Y k ∧ Limited A G J ∧ Processed A G T J ∧
      (∀ e, ∀ t < k, Y e t = X e t) := by
  induction I using Finset.strongInductionOn generalizing S X with
  | _ I ih =>
    by_cases hs : Processed A G S I
    · exact ⟨S,I,X,Subset.refl _,h,hc,hl,hs,fun _ _ _ => rfl⟩
    unfold Processed at hs
    push_neg at hs
    obtain ⟨i,hi,he,hg⟩ := hs
    have ht (R : Cert V) (hr : S ⊆ R)
        (hh : b.openRoom A p R (I.erase i) (freeze X k (innovation A p R (I.erase i)))) :
        ∃ T J Y, graph A S ⊆ graph A T ∧ b.openRoom A p T J Y ∧
          Current A p T J Y k ∧ Limited A G J ∧ Processed A G T J ∧
          (∀ e, ∀ t < k, Y e t = X e t) := by
      obtain ⟨T,J,Y,hu,hj,hc',hl',hs',hx⟩ :=
        ih _ (erase_ssubset hi) hh (current_freeze A p _ _ X k) (hl.next hg)
      refine ⟨T,J,Y,(graph_mono A hr).trans hu,hj,hc',hl',hs',fun e t ht => ?_⟩
      rw [hx e t ht,freeze,if_pos ht]
    exact (b.advance h hc hp hp' hi he).elim (ht S (Subset.refl _)) (ht _ (subset_insert _ _))

theorem next_sweep (hp : 0 ≤ p) (hp' : p < 1) (h : b.openRoom A p S I X)
    (hc : Current A p S I X k) :
    ∃ T J Y, graph A S ⊆ graph A T ∧ b.openRoom A p T J Y ∧
      Current A p T J Y (k+1) ∧ Limited A (graph A S) J ∧ Processed A (graph A S) T J ∧
      (∀ e, ∀ t ≤ k, Y e t = X e t) := by
  have hl : Limited A (graph A S) I := fun _ hj hn => h.1.premises hj hn
  simpa only [Nat.lt_succ_iff] using complete_sweep hp hp' h hc.next hl

end Triadic
