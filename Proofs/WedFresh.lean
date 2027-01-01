import Wedges

/-! Auditing the old generation rule for both wedge processes. -/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Sector
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

theorem wedgeCanon (m : Bool) (n : ℕ) : ∀ e ∈ wedge m n, Canon e := by
  rcases n with _|n
  · simp [wedge]
  cases m with
  | false => exact (fits false (n+1) (by omega)).canon
  | true =>
    rcases n with _|n
    · simp [wedge]; rfl
    · exact (fits true (n+1) (by omega)).canon

theorem wedgeNoCross (m : Bool) (n : ℕ) :
    wedgeAdded m (wedge m n) = wedgeFree m (wedge m n) := by
  have eq (m : Bool) {r : ℕ} (hr : 1 ≤ r) :
      wedgeAdded m (wedge m (age m r)) = wedgeFree m (wedge m (age m r)) :=
    ((fits m _ hr).add hr).trans ((fits m _ hr).freeEq hr).symm
  rcases n with _|n
  · cases m <;> decide +kernel
  cases m with
  | false => exact eq false (r:=n+1) (by omega)
  | true =>
    rcases n with _|n
    · decide +kernel
    · exact eq true (r:=n+1) (by omega)

/-- Every eligible, unblocked source appeared in the latest generation.
In particular, scanning all degree-one points does not add any edge
that a scan of only the latest tips would have missed. -/
theorem wedgeFresh (m : Bool) (n : ℕ) {p q : Point} (hp : eligible m p = true)
    (s : Shoot (wedge m n) p q) : p ∉ vertices (wedge m (n-1)) := by
  have use := (zone m p).mp hp
  have a : mkEdge p q ∈ wedgeFree m (wedge m n) :=
    (free (wedgeCanon _ _)).mpr ⟨_,_,rfl,use,s⟩
  have missing := (Finset.mem_filter.mp a).2.1
  rcases n with _|(_|n)
  · simp [wedge,vertices]
  · simp [wedge,vertices]
  rw [Nat.add_sub_cancel]
  intro old
  have sub : wedge m (n+1) ⊆ wedge m (n+2) := Finset.subset_union_left
  obtain ⟨⟨u,hn,d⟩,clear⟩ := s
  have one : neighbors (wedge m (n+1)) p = {u} := by
    have once : ∀ v ∈ neighbors (wedge m (n+1)) p, v = u := by
      intro v w
      have b := (neighbor_mk (wedgeCanon _ _) _ _).mpr
        (sub ((neighbor_mk (wedgeCanon _ _) _ _).mp w))
      rwa [hn,Finset.mem_singleton] at b
    obtain ⟨v,hv⟩ := (vertex_iff _ _).mp old
    have vu := once v hv
    subst v
    ext z
    rw [Finset.mem_singleton]
    exact ⟨once z,by rintro rfl; exact hv⟩
  have earlier : Shoot (wedge m (n+1)) p q :=
    ⟨⟨u,one,d⟩,fun h => clear ⟨h.1,sub h.2⟩⟩
  apply missing
  rw [stepW m (show 1 ≤ n+1 by omega)]
  apply Finset.mem_union_right
  rw [wedgeNoCross]
  exact (free (wedgeCanon _ _)).mpr ⟨p,q,rfl,use,earlier⟩

#print axioms wedgeNoCross
#print axioms wedgeFresh
end Mosaic
