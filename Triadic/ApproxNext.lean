import Triadic.Diagonal

/-! # Improvement of the input approximation for each new round -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.goodPair (s : Tower) (i j : ℕ) (x y : s.V i) :=
  |s.remainder i (j+1) j (s.lin i j) (s.c i/2) x y| ≤
    s.v i ^ (-1:ℤ) * (s.B i (j+1) (duo x y) + 1)

namespace Cut
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {x y : Point s}

theorem pairs (l : Cut s) {q : ∀ i, s.V i → s.V i → Prop}
    (h : ∀ x y : Point s, (∀ᶠ i in l.L, x i ≠ y i) → ∀ᶠ i in l.L, q i (x i) (y i)) :
    ∀ᶠ i in l.L, ∀ x y, x ≠ y → q i x y := by
  have he := l.all (A := fun i => s.V i × s.V i)
    (p := fun _ a => a.1 ≠ a.2) (q := fun i a => q i a.1 a.2)
    (fun f => h (fun i => (f i).1) (fun i => (f i).2))
  exact he.mono fun _ hi x y => hi (x,y)

theorem Readable.book_bound (hs : l.Readable J) (hxy : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O 0 (fun i => squareBook (s.Z i (J i)) (x i) (y i)) := by
  have hh := ((hs.majorZ Below.refl).cone_bound hs hxy).pow 2
  have hc := hs.common_rate Below.refl hxy
  apply ((hh.sub hc).sub ((hs.diagonal x y).up (by decide))).of_eq
  exact Eventually.of_forall fun i => by ring

theorem Counts.nonedge (hc : l.Counts J bothRoots 1 true (-2)) (hs : l.Readable J)
    (hb : l.SmallBias J (-2)) (hnext : l.O (-4) (fun i => s.bias i (J i)))
    (hxy : ∀ᶠ i in l.L, x i ≠ y i)
    (hmiss : ∀ᶠ i in l.L, duo (x i) (y i) ∉ s.G i (J i+1)) :
    l.O (-2) (fun i => s.remainder i (J i+1) (J i) (s.lin i (J i)) (s.c i/2) (x i) (y i)) := by
  have herr := hc.common hs hb hxy
    (hmiss.mono fun i hi h => hi (s.increasing i (Nat.le_succ _) h))
  have hd := hs.common_rate Below.refl hxy
  have hx := ((hs.x_bound Below.refl).pow 2).soft
  have hz := (hs.majorZ Below.refl).cone_bound hs hxy
  have he := ((herr.scale 2).add ((herr.mulR ((hd.add hx).add hz)).div 2)).add
    (((hs.diagonal x y).div 2).up (by decide))
  have hh := (raw_diff hs Below.refl hxy).add hnext
  apply ((hh.up (by decide)).add (l.rateC.soft.mulL he)).of_eq
  filter_upwards [hmiss] with i hi
  rw [Tower.remainder,Tower.X,sub_right_comm _ (s.x i (J i+1)),
    show s.B i (J i+1) (duo (x i) (y i)) - s.Z i (J i+1) (duo (x i) (y i)) =
      _ from s.W_step i _ _ _,Tower.A,flag_false hi,Tower.bias,Tower.lin,two_F,bookCount]
  ring

theorem Counts.approx_next (hc : l.Counts J bothRoots 1 true (-2)) (hs : l.Readable J)
    (hs' : l.Readable (fun i => J i+1)) (hb : l.SmallBias J (-2))
    (hnext : l.O (-4) (fun i => s.bias i (J i))) :
    ∀ᶠ i in l.L, ∀ x y, x ≠ y → s.goodPair i (J i) x y := by
  apply l.pairs
  intro x y hxy
  rcases l.cases (fun i => duo (x i) (y i) ∈ s.G i (J i+1)) with h|h
  · have hx := (hs'.x_bound Below.refl).soft
    have h₁ := (hs.lin_rate Below.refl).soft.mulL ((hs.majorZ Below.refl).cone_bound hs hxy)
    have h₂ := (l.rateC.div 2).soft.mulL (hs.book_bound hxy)
    have hh := ((hx.neg.sub h₁).sub h₂).save (by decide : (0:ℤ) < 3)
    filter_upwards [hh,h] with i hi he
    have hp := s.v_pos i
    rw [Tower.goodPair,Tower.remainder,Tower.X,s.Z_on he,Tower.B,Tower.A,flag_true he,
      mul_one,sub_right_comm _ (s.x i (J i+1)),sub_self,zero_sub]
    apply hi.trans
    rw [← s.v_sq,zpow_neg_one,inv_mul_eq_div,le_div_iff₀ hp]
    change s.v i ^ (3:ℕ) * _ ≤ _
    linarith only
  have hh := (hc.nonedge hs hb hnext hxy h).save (by decide : (-2:ℤ) < -1)
  filter_upwards [hh,h] with i hi he
  rw [Tower.goodPair,s.B_miss he le_rfl,zero_add,mul_one]
  exact hi

end Cut
end Triadic.Fine
