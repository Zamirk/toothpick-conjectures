import Single

/-!
Permanent holes in the two seeds. Once the possible sources of arrivals
into a vacant region are old or blocked, no tip can ever enter the region.
The finite certificates at the end use the actual growth rule.
-/

namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

private def offsets : Finset ℤ := {-1, 0, 1}

private theorem off {x : ℤ} (lo : -1 ≤ x) (hi : x ≤ 1) : x ∈ offsets := by
  simp [offsets]
  omega

private def Barrier (H : Finset Point) (old now : Finset Edge) : Prop :=
  (∀ p ∈ H, p ∉ vertices now) ∧
  ∀ p ∈ H, ∀ dx ∈ offsets, ∀ dy ∈ offsets,
    let q : Point := (p.1 + dx, p.2 + dy)
    q ∈ H ∨ q ∈ vertices old ∨
      (isDiag (mkEdge q p) = true ∧ oppDiag (mkEdge q p) ∈ now)

private theorem vmono {A B : Finset Edge} (ab : A ⊆ B) : vertices A ⊆ vertices B := by
  intro p h
  obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨e,ab he,hp⟩

private theorem permanent
    (g : ℕ → Finset Edge)
    (mono : ∀ {i j : ℕ}, i ≤ j → g i ⊆ g j)
    (stepper : ∀ {t : ℕ}, 1 ≤ t → g (t+1) = step (g t))
    (canon : ∀ t, ∀ e ∈ g t, Canon e)
    (unit : ∀ t, ∀ e ∈ g t, UnitE e)
    (age : ∀ t, 2 ≤ t → Age (g t) (g (t-1)))
    {H : Finset Point} {n : ℕ} (hn : 2 ≤ n) (bar : Barrier H (g (n-1)) (g n))
    (t : ℕ) : ∀ p ∈ H, p ∉ vertices (g t) := by
  by_cases h : t ≤ n
  · exact fun p hp v => bar.1 p hp (vmono (mono h) v)
  have ht : n ≤ t := by omega
  clear h
  induction t, ht using Nat.le_induction with
  | base => exact bar.1
  | succ t ht ih =>
    intro p hp new
    obtain ⟨q,hq⟩ := (vertex_iff _ _).mp new
    have close := unit_neighbor (unit _) hq
    have edge := (neighbor_mk (canon _) p q).mp hq
    rw [stepper (by omega), step, Finset.mem_union] at edge
    rcases edge with edge | edge
    · exact ih p hp ((vertex_iff _ _).mpr ⟨q,(neighbor_mk (canon _) p q).mpr edge⟩)
    have shot : Shoot (g t) q p := by
      obtain ⟨u,v,eq,s⟩ := shoots edge
      rcases in_mk_edge eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨w,hw,_⟩ := s.1
        exact (ih _ hp ((vertex_iff _ _).mpr ⟨w, by simp [hw]⟩)).elim
      · exact s
    rw [mk_swap] at edge
    have young := age t (by omega) _ _ shot.1.prop (Finset.mem_filter.mp edge).1
    have b := bar.2 p hp (q.1 - p.1) (off (by omega) (by omega))
      (q.2 - p.2) (off (by omega) (by omega))
    have restore : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by
      apply Prod.ext <;> dsimp <;> omega
    have guard : q ∈ H ∨ q ∈ vertices (g (n-1)) ∨
        (isDiag (mkEdge q p) = true ∧ oppDiag (mkEdge q p) ∈ g n) := by
      simpa only [restore] using b
    rcases guard with b|b|⟨diag,block⟩
    · obtain ⟨w,hw,_⟩ := shot.1
      exact ih q b ((vertex_iff _ _).mpr ⟨w,by simp [hw]⟩)
    · exact young (vmono (mono (by omega)) b)
    · exact shot.2 ⟨diag,mono ht block⟩

private def HS : Finset Point :=
  {(1,0),(1,-1),(2,0),(2,-1),(0,1),(-1,1),(0,2),(-1,2)}

private def HP : Finset Point := {(2,-3),(3,-2),(3,-3)}

set_option maxHeartbeats 45000000 in
private theorem wallS : Barrier HS (S 4) (S 5) := by
  unfold Barrier
  decide +kernel

set_option maxHeartbeats 45000000 in
private theorem wallP : Barrier HP (G 0 5) (G 0 6) := by
  unfold Barrier
  decide +kernel

theorem holeS (t : ℕ) (p : Point) (hx : 1 ≤ p.1 ∧ p.1 ≤ 2)
    (hy : -1 ≤ p.2 ∧ p.2 ≤ 0) : p ∉ vertices (S t) := by
  have age (j : ℕ) (h : 2 ≤ j) : Age (S j) (S (j-1)) := by
    have a := (profile (j-1)).1
    rwa [Nat.sub_add_cancel (by omega)] at a
  apply permanent S monoS nextS (fun i => (valid i).2.1) (fun i => (valid i).2.2)
    age (n:=5) (by omega) wallS t p
  simp [HS, Prod.ext_iff]
  omega

theorem holeP (t : ℕ) (p : Point) (hx : 1 ≤ p.1 ∧ p.1 ≤ 2)
    (hy : -1 ≤ p.2 ∧ p.2 ≤ 0) (hd : 2 ≤ p.1-p.2) :
    (p.1+1,p.2-2) ∉ vertices (G 0 t) := by
  have age (j : ℕ) (h : 2 ≤ j) : Age (G 0 j) (G 0 (j-1)) := by
    rw [G0]
    exact stage_age j h
  apply permanent (G 0) (fun h => grow h 0) (fun h => nextG h 0)
    (fun i => (inv 0 i).2.1) (fun i => (inv 0 i).2.2)
    age (n:=6) (by omega) wallP t (p.1+1,p.2-2)
  simp [HP]
  omega

end Single
