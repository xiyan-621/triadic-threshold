import Triadic.Cut

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S : Cert V}
  {G : Graph V} {p s b R L : ℝ} {x y : V} {Z : Finset V}

def vacant (G : Graph V) (x : V) : Finset V := (insert x (row G x))ᶜ

@[simp] theorem mem_vacant : y ∈ vacant G x ↔ y ≠ x ∧ y ∉ row G x := by
  simp [vacant]

theorem common_rows (A : Palette) (S : Cert V) (x y : V) :
    common A S {x,y} = row (graph A S) x ∩ row (graph A S) y := by
  ext z
  rw [common_pair,mem_inter,mem_row,mem_row,mem_graph,mem_graph]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro hz
  rcases mem_insert.mp hz with rfl|h'
  · exact row_self (graph_sound A S) _ (mem_row.mpr (mem_graph.mpr h.1))
  · rw [mem_singleton.mp h'] at h
    exact row_self (graph_sound A S) _ (mem_row.mpr (mem_graph.mpr h.2))

theorem offers_remain (h : y ∈ vacant (graph A S) x) :
    offers A S A.k {x,y} ⊆ remaining A (coords V A) (graph A S) x := by
  obtain ⟨hne,hn⟩ := mem_vacant.mp h
  intro i hi
  have hsub := offers_sub S (card_pair hne.symm) le_rfl A.top hi
  refine mem_filter.mpr ⟨hsub,?_,mem_coords.mp hsub,?_,?_⟩
  · rw [spine_of_offer hi];simp
  · rw [spine_of_offer hi];exact fun he => hn (mem_row.mpr he)
  obtain ⟨W,hW,rfl⟩ := mem_image.mp hi
  intro e he
  obtain ⟨a,ha,z,hz,rfl⟩ := mem_links.mp he
  exact mem_graph.mpr ((mem_common.mp ((mem_powersetCard.mp hW).1 hz)).2 _ ha)

theorem supply_linear (hk : 2 ≤ A.k) (hR : 0 < R)
    (hL : 2*(A.k:ℝ) ≤ L) (hF : 4*R*A.k.factorial ≤ L) (S : Cert V) (x y : V) :
    R * (((row (graph A S) y ∩ row (graph A S) x).card:ℝ) - L) ≤
      (offers A S A.k {x,y}).card := by
  rw [inter_comm,← common_rows]
  let M : ℝ := (common A S {x,y}).card
  change R * (M - L) ≤ _
  by_cases hm : M ≤ L
  · exact (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr hm)).trans (Nat.cast_nonneg _)
  have hm0 : 0 ≤ M := by unfold M;positivity
  have hk' : (2:ℝ) ≤ A.k := by exact_mod_cast hk
  have ha := offers_lower S {x,y} hk (u := M/2) (by linarith) (by change _ ≤ M;linarith)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.k.factorial by positivity)
  refine le_trans ?_ ha
  have h := mul_le_mul_of_nonneg_right (show 4*R*A.k.factorial ≤ M by linarith) hm0
  have hl := mul_nonneg (show (0:ℝ) ≤ A.k.factorial by positivity)
    (mul_nonneg hR.le (show 0 ≤ L by linarith))
  linarith only [h,hl]

theorem total_supply (hk : 2 ≤ A.k) (hR : 0 < R)
    (hL : 2*(A.k:ℝ) ≤ L) (hF : 4*R*A.k.factorial ≤ L)
    (hz : Z ⊆ vacant (graph A S) x) :
    R * (crossCount (graph A S) Z (row (graph A S) x) - L*Z.card) ≤
      (remaining A (coords V A) (graph A S) x).card := by
  let B := fun y => offers A S A.k {x,y}
  have hd : (↑Z : Set V).PairwiseDisjoint B := by
    intro y hy z _ hne
    refine offers_disjoint _ _ _ (fun he => ?_)
    have h : y ∈ ({x,z} : Edge V) := he ▸ (show y ∈ ({x,y} : Edge V) by simp)
    exact hne (mem_singleton.mp ((mem_insert.mp h).resolve_left (mem_vacant.mp (hz hy)).1))
  have sub : Z.biUnion B ⊆ remaining A (coords V A) (graph A S) x := by
    intro i hi
    obtain ⟨y,hy,hi⟩ := mem_biUnion.mp hi
    exact offers_remain (hz hy) hi
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  rw [card_biUnion hd,Nat.cast_sum]
  have hl : L * Z.card = ∑ _ ∈ Z, L := by rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [crossCount,hl,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun y _ => supply_linear hk hR hL hF S x y

theorem supply_bound (hk : 2 ≤ A.k) (hR : 0 < R)
    (hL : 2*(A.k:ℝ) ≤ L) (hF : 4*R*A.k.factorial ≤ L)
    (hs : 0 < s) (hb : 0 < b) (hp : 16*b ≤ p*s)
    (hc : Controlled A p s (graph A S)) (hz : Z ⊆ vacant (graph A S) x) :
    8*b*R * (crossCount (graph A S) Z (row (graph A S) x) - L*Z.card) ≤
      s * ((row (graph A S) x).card+s) := by
  rw [mul_assoc (8*b) R]
  apply le_trans (mul_le_mul_of_nonneg_left (total_supply hk hR hL hF hz) (by positivity))
  have h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ)
    (remaining A (coords V A) (graph A S) x).card)
  linarith only [h,mul_le_mul_of_nonneg_left (hc x) hs.le]

end Triadic
