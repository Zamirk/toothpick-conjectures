import Pieces

/-! If the two ends of a new edge both proposed it, either end assigns the
same wedges to the edge. The possible difficulty is at the zigzag boundaries.
On those paths a diagonal proposal always goes beyond the current frontier,
whereas an axial proposal always changes checkerboard color. -/

namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

private theorem shotEdge {t : ℕ} (ht : 1 ≤ t) {p q : Point} (h : Shoot (S t) p q) :
    mkEdge p q ∈ S (t+1) := by
  rw [nextS ht,step,Finset.mem_union,add_iff]
  exact .inr (.inl h)

private theorem activeEdge {t : ℕ} {p q : Point} (h : Shoot (S t) p q) :
    ∃ u, mkEdge p u ∈ S t := by
  obtain ⟨u,n,_⟩ := h.1
  exact ⟨u,(neighbor_mk (valid t).2.1 p u).mp (by simp [n])⟩

private theorem diagBoth {t : ℕ} (ht : 1 ≤ t) {p q : Point}
    (h : Shoot (S t) p q) (j : Shoot (S t) q p) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨age,c,pf⟩ := profile t
    have cp := age p _ h.1.prop (shotFree h)
    have cq := age q _ j.1.prop (shotFree j)
    obtain ⟨u,n,_⟩ := h.1
    obtain ⟨v,m,_⟩ := j.1
    have a := (pf p cp u (by simp [n])).2
    have b := (pf q cq v (by simp [m])).2
    have e := shotEdge ht h
    have near := edgeNear e
    have ne := ((valid _).2.2 _ e).2.2.2.2
    have diff : p ≠ q := by
      rintro rfl
      simp [mkEdge] at ne
    unfold Near at near
    have sep : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun v => diff (Prod.ext v.1 v.2)
    omega

private theorem coreOrRay {m : Bool} {v : Point} (hp : Zone m 0 v) :
    Core m 0 v ∨ ∃ (f : Point → Point) (x : ℤ), Wall f ∧ 0 ≤ x ∧ v = f (beam 0 x) := by
  by_cases hh : Core m 0 v
  · exact .inl hh
  right
  by_cases hy : v.2 = v.1 / 2
  · refine ⟨id,v.1,Or.inl rfl,?_,?_⟩
    · cases m <;> simp [Zone] at hp <;> omega
    · simp [beam,Prod.ext_iff,hy]
  cases m with
  | false =>
    refine ⟨F,v.1,.inr (.inl rfl),?_,?_⟩ <;>
      simp [F,Core,Zone,beam,Prod.ext_iff] at hp hh ⊢ <;> omega
  | true =>
    refine ⟨J,v.2,.inr (.inr rfl),?_,?_⟩ <;>
      simp [J,Core,Zone,beam,Prod.ext_iff] at hp hh ⊢ <;> omega

private theorem keepZone {t : ℕ} (ht : 1 ≤ t) {m : Bool} {p q : Point}
    (h : Shoot (G 0 t) p q) (d : p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    (bounds : q.1 ≤ t ∧ q.2 ≤ t) (z : Zone m 0 p) : Zone m 0 q := by
  rcases coreOrRay z with core|⟨f,x,hf,hx,rfl⟩
  · apply confined (t:=t+1) (by omega) core
    rw [nextG ht]
    exact Finset.mem_union_right _ h.added
  obtain ⟨u,n,a⟩ := h.1
  obtain ⟨rfl,rfl⟩ := (wallSingle (by omega) ht hx hf u).mp n
  rcases hf with rfl|rfl|rfl <;>
    dsimp [Aim,F,J,beam,branchDirs] at d a <;> split_ifs at a <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a <;> omega

private theorem keepTop {t : ℕ} (ht : 3 ≤ t) {p q : Point} {m : Bool}
    (h : Shoot (S t) p q) (j : Shoot (S t) q p)
    (z : Zone m 0 (T true p)) : Zone m 0 (T true q) := by
  have hp : Region true p := by
    cases m <;> simp [Zone,Region,T,dx,sy,A,B] at z ⊢ <;> omega
  have s := (Single.shot (by omega) (matchesAll true t (by omega)) hp q).mp h
  apply keepZone (tick_pos true (by omega)) s
  · have d := diagBoth (by omega) h j
    simp [T,dx,sy,d]
  · obtain ⟨v,e⟩ := activeEdge j
    have a := speedS e
    have b := speedS ((show Sym J from .inr (.inl rfl)).stable t _ _ e)
    simp [T,dx,sy,tick,J] at b ⊢
    omega
  · exact z

private theorem noBackL {t : ℕ} (ht : 3 ≤ t) {x : ℤ} (hx : 1 ≤ x) {q : Point}
    (h : Shoot (S t) (L x) q) (j : Shoot (S t) q (L x)) : False := by
  have d := diagBoth (by omega) h j
  obtain ⟨v,e⟩ := activeEdge j
  have b := speedS e
  obtain ⟨u,n,a⟩ := h.1
  obtain ⟨rfl,rfl⟩ := (whenL (by omega) hx u).mp n
  dsimp [L,Aim,branchDirs] at d a
  split_ifs at a <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a <;> omega

private theorem downRegion {p : Point} : D p ↔ Region false p := by
  simp [D,Zone,Region,T,dx,sy,A,B,F]
  omega

private theorem keepDown {t : ℕ} (ht : 3 ≤ t) {p q : Point}
    (h : Shoot (S t) p q) (j : Shoot (S t) q p) (z : D p) : D q := by
  rw [downRegion] at z ⊢
  rcases splitRegion z with hd|⟨x,hx,rfl|rfl⟩|⟨_,a,b,_⟩
  · exact confineS hd (shotEdge (by omega) h)
  · exact (noBackL ht hx h j).elim
  · have f := flipSym false
    have a := f.shot (f.stable t) h
    have b := f.shot (f.stable t) j
    rw [f.twice] at a b
    exact (noBackL ht hx a b).elim
  · obtain ⟨u,n,_⟩ := h.1
    exact (holeS t p a b ((vertex_iff _ _).mpr ⟨u,by simp [n]⟩)).elim

theorem reciprocal {t : ℕ} (ht : 3 ≤ t) {p q : Point}
    (h : Shoot (S t) p q) (j : Shoot (S t) q p) :
    (E p → E q) ∧ (N p → N q) ∧ (D p → D q) :=
  ⟨keepTop (m:=false) ht h j,keepTop (m:=true) ht h j,keepDown ht h j⟩

#print axioms reciprocal
end Mosaic
