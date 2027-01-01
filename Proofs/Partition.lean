import Regions
import Reciprocal

/-! Count the contributions of disjoint source regions, including edges
proposed from both ends. The narrow sectors own the shared boundaries. -/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

/-- All proposals of the same accepted edge assign the same membership. -/
def Consistent (t : ℕ) (r : Point → Prop) : Prop :=
  ∀ ⦃p q⦄, Shoot (S t) p q → Shoot (S t) q p → r p → r q

theorem consistentInside {t} (ht : 3 ≤ t) : Consistent t Inside := by
  rintro p q h j ⟨e,n,d⟩
  have a := reciprocal ht h j
  have b := reciprocal ht j h
  exact ⟨a.1 e,fun v => n (b.2.1 v),fun v => d (b.2.2 v)⟩

theorem consistentN {t} (ht : 3 ≤ t) : Consistent t N :=
  fun _ _ h j => (reciprocal ht h j).2.1

theorem consistentD {t} (ht : 3 ≤ t) : Consistent t D :=
  fun _ _ h j => (reciprocal ht h j).2.2

theorem Consistent.pull {r t f} (h : Consistent t r) (s : Single.Sym f) :
    Consistent t (r ∘ f) :=
  fun _ _ a b => h (s.shot (s.stable t) a) (s.shot (s.stable t) b)

noncomputable def size (t : ℕ) (r : Point → Prop) := (piece (S t) r).card

theorem splitSize {t : ℕ} (r s : Point → Prop)
    (hr : Consistent t r) (hd : ∀ p, r p → ¬s p) :
    size t (fun p => r p ∨ s p) = size t r + size t s := by
  have union : piece (S t) (fun p => r p ∨ s p) = piece (S t) r ∪ piece (S t) s := by
    ext e
    simp only [Finset.mem_union,mem_piece]
    constructor
    · rintro ⟨a,p,q,h,(w|w),j⟩
      · exact .inl ⟨a,p,q,h,w,j⟩
      · exact .inr ⟨a,p,q,h,w,j⟩
    · rintro (⟨a,p,q,h,w,j⟩|⟨a,p,q,h,w,j⟩)
      · exact ⟨a,p,q,h,.inl w,j⟩
      · exact ⟨a,p,q,h,.inr w,j⟩
  have dj : Disjoint (piece (S t) r) (piece (S t) s) := by
    apply Finset.disjoint_left.mpr
    intro e a b
    obtain ⟨_,p,q,rfl,v,h⟩ := mem_piece.mp a
    obtain ⟨_,u,w,g,z,k⟩ := mem_piece.mp b
    rcases in_mk_edge g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hd _ v z
    · exact hd _ (hr h k v) z
  unfold size
  rw [union,Finset.card_union_of_disjoint dj]

private def onEdge (f : Point → Point) (e : Edge) : Edge := mkEdge (f e.1) (f e.2)

private theorem mapMk (f : Point → Point) (p q : Point) :
    onEdge f (mkEdge p q) = mkEdge (f p) (f q) := by
  rcases mk_cases p q with a|a <;> rw [a]
  · rfl
  · exact mk_swap _ _

theorem sizeSym (t : ℕ) (r : Point → Prop) {f} (s : Single.Sym f) :
    size t (r ∘ f) = size t r := by
  have transfer {a b : Point → Prop} (d : ∀ p, a p → b (f p))
      (e) (h : e ∈ piece (S t) a) : onEdge f e ∈ piece (S t) b := by
    obtain ⟨_,p,q,rfl,v,k⟩ := mem_piece.mp h
    have l := s.shot (s.stable t) k
    rw [mapMk,mem_piece]
    exact ⟨add_iff.mpr (.inl l),_,_,rfl,d _ v,l⟩
  have twice {a} (e) (h : e ∈ piece (S t) a) : onEdge f (onEdge f e) = e := by
    obtain ⟨_,p,q,rfl,_⟩ := mem_piece.mp h
    rw [mapMk,mapMk,s.twice,s.twice]
  exact Finset.card_bij' (fun e _ => onEdge f e) (fun e _ => onEdge f e)
    (transfer (fun _ v => v)) (transfer (fun p v => by change r (f (f p)); rw [s.twice]; exact v))
    twice twice

theorem eastSplit (t : ℕ) (ht : 3 ≤ t) :
    size t E = size t Inside + (size t Upper + size t Lower) := by
  have shape : E = fun p => Inside p ∨ Upper p ∨ Lower p := by
    funext p
    apply propext
    unfold Upper Lower Inside
    tauto
  have d1 : ∀ p, Inside p → ¬(Upper p ∨ Lower p) := by
    unfold Upper Lower Inside; intro p; tauto
  have d2 : ∀ p, Upper p → ¬Lower p := by
    intro p
    rw [upper_iff,lower_iff]
    omega
  have c1 : Consistent t Upper := by
    intro p q h j w
    have a := reciprocal ht h j
    exact ⟨a.1 w.1,a.2.1 w.2⟩
  rw [shape,splitSize Inside (fun p => Upper p ∨ Lower p) (consistentInside ht) d1,
    splitSize Upper Lower c1 d2]

theorem partition (t : ℕ) (ht : 3 ≤ t) :
    (addedEdges (S t)).card = 4 * size t Inside + 2 * size t N + 2 * size t D := by
  have sj : Single.Sym J := .inr (.inl rfl)
  have sc : Single.Sym C := .inr (.inr (.inl rfl))
  have sk : Single.Sym K := .inr (.inr (.inr rfl))
  have cover : addedEdges (S t) = piece (S t) (fun p =>
      Inside p ∨ Inside (J p) ∨ Inside (C p) ∨ Inside (K p) ∨
      N p ∨ N (C p) ∨ D p ∨ D (J p)) := by
    ext e
    refine ⟨fun h => ?_,fun h => (mem_piece.mp h).1⟩
    obtain ⟨p,q,equ,a⟩ := shoots h
    exact mem_piece.mpr ⟨h,p,q,equ,cover_shot a,a⟩
  rw [cover]
  change size t _ = _
  erw [splitSize Inside (fun p => (Inside ∘ J) p ∨ (Inside ∘ C) p ∨ (Inside ∘ K) p ∨ N p ∨ (N ∘ C) p ∨ D p ∨ (D ∘ J) p) (consistentInside ht) (by
    intro p; simp only [Function.comp_apply,inside_iff,north_iff,down_iff,J,C,K]; omega)]
  erw [splitSize (Inside ∘ J) (fun p => (Inside ∘ C) p ∨ (Inside ∘ K) p ∨ N p ∨ (N ∘ C) p ∨ D p ∨ (D ∘ J) p) ((consistentInside ht).pull sj) (by
    intro p; simp only [Function.comp_apply,inside_iff,north_iff,down_iff,J,C,K]; omega)]
  erw [splitSize (Inside ∘ C) (fun p => (Inside ∘ K) p ∨ N p ∨ (N ∘ C) p ∨ D p ∨ (D ∘ J) p) ((consistentInside ht).pull sc) (by
    intro p; simp only [Function.comp_apply,inside_iff,north_iff,down_iff,J,C,K]; omega)]
  erw [splitSize (Inside ∘ K) (fun p => N p ∨ (N ∘ C) p ∨ D p ∨ (D ∘ J) p) ((consistentInside ht).pull sk) (by
    intro p; simp only [Function.comp_apply,inside_iff,north_iff,down_iff,J,C,K]; omega)]
  erw [splitSize N (fun p => (N ∘ C) p ∨ D p ∨ (D ∘ J) p) (consistentN ht) (by
    intro p; simp only [Function.comp_apply,north_iff,down_iff,J,C]; omega)]
  erw [splitSize (N ∘ C) (fun p => D p ∨ (D ∘ J) p) ((consistentN ht).pull sc) (by
    intro p; simp only [Function.comp_apply,north_iff,down_iff,J,C]; omega)]
  erw [splitSize D (fun p => (D ∘ J) p) (consistentD ht) (by
    intro p; simp only [Function.comp_apply,down_iff,J]; omega)]
  rw [sizeSym t Inside sj,sizeSym t Inside sc,sizeSym t Inside sk,sizeSym t N sc,sizeSym t D sj]
  omega

#print axioms partition
end Mosaic
