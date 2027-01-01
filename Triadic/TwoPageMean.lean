import Triadic.TriangleMean

/-! # Moments of a marked spine with two ordered distinct pages -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def triGraph (u v a : ℕ) : Edges := {{u,v}} ∪ page u v a
def triInk {s : Tower} (u v a : ℕ) (K M : Kernel s) : Ink s :=
  writeOn (solid K) (page u v a) M

def bookMean {s : Tower} (A : SetOf) (u v a b : ℕ) (ρ : Pins s) (K M N : Kernel s) :=
  pageMean A (triGraph u v a) u v b ρ (triInk u v a K M) N N

variable {A : SetOf} {u v a b : ℕ}

theorem ForkAt.not_page (p : ForkAt A u v a) : ({u,v} : Edge ℕ) ∉ page u v a :=
  fun hh => p.va (mem_page hh p.ua).1

theorem ForkAt.double (p : ForkAt A u v a) (hb : b ∈ A) (hba : b ∉ ({u,v,a} : SetOf)) :
    LastPage A (triGraph u v a) u v b := by
  refine ⟨p.last.whole_dom,p.last.whole,mem_union_left _ (mem_singleton_self _),hb,?_⟩
  rw [triGraph,on_union,page_pts,show pts ({{u,v}} : Edges) = {u,v} by ext;simp]
  simp only [mem_union,mem_insert,mem_singleton] at *
  tauto

theorem tri_word {s : Tower} (p : ForkAt A u v a) (K M : Kernel s) (i : ℕ) (x : Map (s.V i)) :
    word (triGraph u v a) (triInk u v a K M i) x =
      K i (edge x {u,v}) * M i (edge x {u,a}) * M i (edge x {v,a}) := by
  rw [triGraph,triInk,write_page p.uv p.ua p.last.free,word,prod_singleton,solid,
    path,edge_duo x u a,edge_duo x v a,mul_assoc]

theorem tri_value {s : Tower} (p : ForkAt A u v a) (ρ : Pins s) (K M : Kernel s) :
    value A ∅ (triGraph u v a) ρ (triInk u v a K M) = triangleMean A u v a ρ K M M :=
  (Cut.page_equal p.last ρ (solid K) M).symm

theorem book_swap {s : Tower} (p : ForkAt A u v a) (q : ForkAt A u v b)
    (ρ : Pins s) (K M N : Kernel s) :
    bookMean A u v a b ρ K M N = bookMean A u v b a ρ K N M := by
  funext i
  apply mass_congr
  intro x _
  dsimp only [words]
  rw [tri_word p,tri_word q]
  ring

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {ρ : Pins s} {K M : Kernel s}

theorem triangle_back (p : ForkAt A u v a) (hj : l.Timed J ε j) (ρ : Pins s)
    {r : ℝ} (hm : ∀ k, l.Timed J ε k →
      l.Near ε (triangleMean A u v a ρ (s.edges k) M M) r) :
    l.SpineValue J ε A (triGraph u v a) u v ρ (triInk u v a (s.innov j) M) r := by
  constructor
  · simpa only [triInk,writeOn,if_neg p.not_page,solid] using hj.Z.dated
  intro k hk
  have he := hm k hk
  rw [← tri_value p] at he
  apply he.of_eq
  filter_upwards with i
  apply mass_congr
  intro x _
  apply congrFun
  apply word_eq
  intro e he'
  dsimp only [triInk,writeOn,solid]
  by_cases he : e = {u,v}
  · subst e;simp [p.not_page]
  have hh := (mem_union.mp he').resolve_left (by simpa using he)
  simp [hh,he]

theorem tri_noise (hj : l.Timed J ε j) (hk : l.Timed J ε k) (u v a : ℕ) :
    ∀ e ∈ triGraph u v a,
      l.ObservedZ J (triInk u v a (s.innov j) (s.innov k)) e := by
  intro e _
  by_cases he : e ∈ page u v a
  · exact ⟨k,hk.le,Eventually.of_forall fun _ => if_pos he⟩
  exact ⟨j,hj.le,Eventually.of_forall fun _ => if_neg he⟩

theorem book_ZZB (h : l.Regular J) (p : ForkAt A u v a) (hb : b ∈ A)
    (hba : b ∉ ({u,v,a} : SetOf)) (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (ρ : Pins s) :
    l.Near ε (bookMean A u v a b ρ (s.innov j) (s.innov k) (s.edges k)) (two.root/2) := by
  have hn := tri_noise hj hk u v a
  have hm : l.Raw J (triGraph u v a) (triInk u v a (s.innov j) (s.innov k)) :=
    fun e he => .inl (.inl (hn e he))
  have hz := triangle_back p hj ρ (fun _ ht => tri_BZZ h p ht hk hk ρ)
  have hw := tri_ZZZ h p hj hk hk ρ
  rw [← tri_value p] at hw
  have h₀ := page_ZZ h (p.double hb hba) hn hk hk ρ
  exact (page_BB h (p.double hb hba) hm hz hk hk hw h₀).change (by ring)

theorem book_ZBB (h : l.Regular J) (p : ForkAt A u v a) (hb : b ∈ A)
    (hba : b ∉ ({u,v,a} : SetOf)) (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (ρ : Pins s) :
    l.Near ε (bookMean A u v a b ρ (s.innov j) (s.edges k) (s.edges k))
      (2*two.root^3+2*two.root) := by
  have hm := (hj.Z.dated.single ({u,v} : Edge ℕ)).join hk.le (page u v a)
  have hz := triangle_back p hj ρ (fun _ ht => tri_BBB h p ht hk hk ρ)
  have hw := tri_ZBB h p hj hk hk ρ
  rw [← tri_value p] at hw
  have hsub : b ∉ ({u,v} : SetOf) := by
    simp only [mem_insert,mem_singleton] at hba ⊢; tauto
  have q : ForkAt A u v b :=
    ⟨p.cu,p.cv,hb,p.uv,touch (mem_insert_self _ _) hsub,touch (by simp) hsub⟩
  have h₀ := book_ZZB h q p.ca (by
    simp only [mem_insert,mem_singleton] at hba ⊢;simp [p.va.symm,p.ua.symm];tauto) hj hk ρ
  rw [book_swap q p] at h₀
  exact (page_BB h (p.double hb hba) hm hz hk hk hw h₀).change (by ring)

end Cut
end Triadic.Fine
