import Triadic.Charges

/-! # Absolute moment bounds on assigned graphs and on arbitrary unrooted graphs -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V]

theorem density_translate (A R : SetOf) (B : Edges) (ρ : Map V) (m : Marks V) (c : ℝ) :
    density A R B ρ (fun e a => m e a+c) =
      ∑ D ∈ B.powerset, density A R D ρ m * c^(B \ D).card := by
  unfold density word
  simp only [prod_add,prod_const,mass_sum,mass_mul]

theorem density_le {A R : SetOf} {B : Edges} {ρ : Map V} {m n : Marks V}
    (h : ∀ x ∈ pinned A R ρ, ∀ e ∈ B, |m e (edge x e)| ≤ n e (edge x e)) :
    |density A R B ρ m| ≤ density A R B ρ n :=
  mass_dom fun x hx => word_abs_le (h x hx)

theorem density_empty_pin (A : SetOf) (B : Edges) (ρ : Map V) (m : Marks V) :
    density A ∅ B ρ m = (∑ x ∈ inj V A, word B m x)/(Fintype.card V:ℝ)^A.card := by
  simp [density,mass,pinned]

end Triadic.Names

namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R : SetOf} {B D : Edges}

theorem vault_translate (m : Ink s) (c : ℕ → ℝ) (ρ : Pins s)
    (he : ∀ i e a, s.vault J i e a = m i e a + c i)
    (hc : l.O 0 c) (h : ∀ D ⊆ B, l.O 0 (value A R D ρ m)) :
    l.O 0 (value A R B ρ (s.vault J)) := by
  have hh := Rate.sum (S := B.powerset) (F := fun i D =>
    value A R D ρ m i * c i ^ (B \ D).card) (fun D hd =>
      (h D (mem_powerset.mp hd)).mulR (hc.pow _))
  exact hh.of_eq (Eventually.of_forall fun i => by
    simp only [value,show s.vault J i = fun e a => m i e a + c i by
      funext e a;exact he _ _ _,density_translate])

theorem directed_bound (hs : l.Readable J) (hb : pts B ⊆ A) (hr : R ⊆ A)
    (ho : Can R B) (ρ : Pins s) : l.O 0 (value A R B ρ (s.vault J)) := by
  let τ : Clock := fun i _ => J i
  refine vault_translate (s.noise τ) s.pad ρ (fun _ _ _ => rfl) l.pad_rate ?_
  intro D hd
  obtain ⟨w,hw⟩ := ho.sub hd
  have hh : l.Past J D τ := Eventually.of_forall fun _ _ _ => le_rfl
  apply (signed hs ((pts_mono hd).trans hb) hr hw.orient hh ρ).up
  have hc := (ho.sub hd).size
  unfold grade
  omega

theorem latest_majorizes {i k : ℕ} (hs : s.safe i k) (a : Edge (s.V i)) :
    0 ≤ s.Z i k a + s.cap i := by linarith only [s.Z_min hs.2.1 le_rfl a]

theorem unrooted_test {i k : ℕ} (hs : s.safe i k) (hb : pts B ⊆ A)
    (ht : (A,∅,B,∅) ∈ library i) (ρ : Map (s.V i)) :
    |density A ∅ B ρ (fun _ a => s.Z i k a + s.cap i)| ≤ s.u i * s.cap i ^ B.card := by
  have hh := (s.read hs (A,∅,B,∅) ht hb).1
  let X := s.sheet i k
  let c := lowerEnd (s.t i)
  let N := (Fintype.card (s.V i):ℝ)
  let m : Marks (s.V i) := fun _ a => X a (s.T i)+c
  have hbox : lowerEnd (s.t i) = (s.data i).b.l := (s.data i).cost.box.symm
  have he : (fun (_ : Edge ℕ) a => s.Z i k a + s.cap i) =
      fun e a => s.t i ^ 2 * m e a := by
    funext e a
    unfold m X c
    rw [mul_add,s.last hs,hbox,s.lower_cap]
    rfl
  have hp : 0 ≤ density A ∅ B ρ (fun _ a => s.Z i k a + s.cap i) :=
    Names.mass_nonneg fun x _ => word_nonneg (m := fun _ a => s.Z i k a + s.cap i)
      fun e _ => latest_majorizes hs (edge x e)
  rw [abs_of_nonneg hp,he,density_scale,density_empty_pin]
  have hn : 0 < N := by unfold N;exact_mod_cast Fintype.card_pos
  have hc : s.cap i = s.t i ^ 2 * c := by
    unfold c;rw [hbox,s.lower_cap]
  change (s.t i^2)^B.card * ((∑ x ∈ inj (s.V i) A, word B m x)/N^A.card) ≤ _
  change (∑ x ∈ inj (s.V i) A, word B m x) ≤ s.u i * N^A.card * c^B.card at hh
  rw [hc,mul_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (s.t i^2)^B.card)).trans
    (le_of_eq (by ring))

theorem all_bound (hs : l.Readable J) (hb : pts B ⊆ A) (ρ : Pins s) :
    l.O 0 (value A ∅ B ρ (s.vault J)) := by
  refine vault_translate (s.limit J) (fun i => s.pad i - s.cap i) ρ (fun i e a => ?_)
    (l.pad_rate.sub l.cap_rate) ?_
  · unfold Tower.vault Tower.env Tower.limit
    ring
  intro D hd
  refine (l.rateU.mulR (l.cap_rate.pow D.card)).of_le ?_
  filter_upwards [hs,l.ev (spec_eventually (A,∅,D,∅))] with i hi ht
  exact (unrooted_test hi ((pts_mono hd).trans hb) ht (ρ i)).trans (le_abs_self _)

theorem majorant (hs : l.Readable J) (hb : pts B ⊆ A) (hr : R ⊆ A)
    (ho : Tame R B) (ρ : Pins s) : l.O 0 (value A R B ρ (s.vault J)) := by
  rcases ho with rfl|ho
  · exact all_bound hs hb ρ
  exact directed_bound hs hb hr ho ρ

end Triadic.Fine.Cut
