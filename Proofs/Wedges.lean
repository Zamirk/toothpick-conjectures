import WedRegion
import Pieces

/-!
Comparison of the independent wedge automata with the plus automaton.
No counts or formulas for any of the three processes are assumed.
-/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
namespace Sector
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

variable {m : Bool} {H : Finset Edge} {t : ℕ} {p q : Point}

theorem armCorners (hp : Core m 0 p) (a : Arm (G 0 t) p q) :
    Zone m 0 (p.1,q.2) ∧ Zone m 0 (q.1,p.2) := by
  have n := raw_unit (inv _ _).2.2 (raw_of_proposes a.prop)
  rcases mk_cases p q with eq|eq <;> rw [eq] at n <;>
    cases m <;> simp [Core,Zone] at n hp ⊢ <;> omega

theorem Fits.clear (h : Fits m H t) (ht : 1 ≤ t) (hp : Zone m 0 p) (a : Arm (G 0 t) p q) :
    Clear H p q ↔ Clear (G 0 t) p q := by
  constructor
  · intro c
    have ne : p ≠ (0,0) := by
      rintro rfl
      obtain ⟨u,n,_⟩ := a
      exact plusCenter ht u n
    rcases split hp ne with hc|⟨f,x,hf,hx,rfl⟩
    · obtain ⟨l,r⟩ := armCorners hc a
      rintro ⟨d,o⟩
      rw [opp_mk] at o
      apply c
      rw [opp_mk]
      exact ⟨d, h.inner _ _ (.inl l) (.inl r) o⟩
    · exact wallClear (by omega) ht (by omega) hf.1 a
  · intro c
    rintro ⟨d,o⟩
    rcases h.outer _ o with e|⟨rfl,z⟩
    · exact c ⟨d,e⟩
    rw [opp_mk] at z
    simp [Zone] at hp
    rcases in_mk_edge z with z|z <;> simp [Prod.ext_iff] at z <;> omega

theorem Fits.shoot (h : Fits m H t) (ht : 1 ≤ t) (hp : Zone m 0 p) (q : Point) :
    Shoot H p q ↔ Shoot (G 0 t) p q := by
  have eq : Arm H p q ↔ Arm (G 0 t) p q := by simp only [Arm,h.one ht hp]
  exact ⟨fun s => ⟨eq.mp s.1, (h.clear ht hp (eq.mp s.1)).mp s.2⟩,
    fun s => ⟨eq.mpr s.1, (h.clear ht hp s.1).mpr s.2⟩⟩

theorem Fits.freeEq (h : Fits m H t) (ht : 1 ≤ t) :
    wedgeFree m H = piece (G 0 t) (Zone m 0) := by
  ext e
  rw [free h.canon,mem_piece]
  constructor
  · rintro ⟨p,q,rfl,hp,s⟩
    have z := (h.shoot ht hp q).mp s
    exact ⟨z.added,p,q,rfl,hp,z⟩
  · rintro ⟨_,p,q,rfl,hp,s⟩
    exact ⟨p,q,rfl,hp,(h.shoot ht hp q).mpr s⟩

/-- Each eligible proposal that survives the old graph's tests is also
accepted globally. This rules out competing new diagonals in the wedge. -/
theorem Fits.sub (h : Fits m H t) (ht : 1 ≤ t) :
    wedgeFree m H ⊆ addedEdges (G 0 t) := by
  rw [h.freeEq ht]
  exact fun _ a => (mem_piece.mp a).1

theorem Fits.add (h : Fits m H t) (ht : 1 ≤ t) :
    wedgeAdded m H = piece (G 0 t) (Zone m 0) := by
  rw [← h.freeEq ht]
  ext e
  rw [wedgeAdded,Finset.mem_filter]
  refine ⟨And.left,fun w => ⟨w,?_⟩⟩
  rintro ⟨d,o⟩
  have z := h.sub ht o
  rw [freeG] at z
  exact (Finset.mem_filter.mp (h.sub ht w)).2 ⟨d,z⟩

theorem enabled (ht : 1 ≤ t) (hp : Inside m p) (a : Shoot (G 0 t) p q) :
    Zone m 0 p := by
  rcases hp with z|rfl
  · exact z
  · obtain ⟨u,n,_⟩ := a.1
    exact (plusCenter ht u n).elim

theorem Fits.next (h : Fits m H t) (ht : 1 ≤ t) :
    Fits m (H ∪ wedgeAdded m H) (t+1) := by
  rw [h.add ht]
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with old|new
    · exact (h.outer e old).imp_left (fun w => grow (Nat.le_succ t) 0 w)
    · left
      rw [nextG ht]
      exact Finset.mem_union_right _ (mem_piece.mp new).1
  · intro p q hp hq he
    rw [nextG ht,step,Finset.mem_union] at he
    rcases he with old|new
    · exact Finset.mem_union_left _ (h.inner p q hp hq old)
    · apply Finset.mem_union_right
      refine mem_piece.mpr ⟨new,?_⟩
      rcases shots.mp new with s|s
      · exact ⟨p,q,rfl,enabled ht hp s,s⟩
      · exact ⟨q,p,mk_swap q p,enabled ht hq s,s⟩

def age (m : Bool) (t : ℕ) := if m then t+1 else t

theorem start (m : Bool) : Fits m (wedge m (age m 1)) 1 := by
  constructor
  · cases m <;> decide +kernel
  · have chk : ∀ e ∈ G 0 1, Inside m e.1 → Inside m e.2 → e ∈ wedge m (age m 1) := by
      cases m <;> unfold Inside Zone <;> decide +kernel
    intro p q hp hq he
    have w := chk _ he
    rcases mk_cases p q with e|e <;> rw [e] at w ⊢
    · exact w hp hq
    · exact w hq hp

theorem fits (m : Bool) (t : ℕ) (ht : 1 ≤ t) : Fits m (wedge m (age m t)) t := by
  induction t,ht using Nat.le_induction with
  | base => exact start m
  | succ t ht ih =>
    have ok : 1 ≤ age m t := by unfold age; split <;> omega
    rw [show age m (t+1) = age m t + 1 by cases m <;> rfl, stepW m ok]
    exact ih.next ht

end Sector

open Sector

theorem wideCount (r : ℕ) (hr : 1 ≤ r) :
    b (r+1) = (piece (G 0 r) (Zone false 0)).card := by
  rw [b,incW false hr]
  exact congrArg Finset.card ((fits false r hr).add hr)

theorem narrowCount (r : ℕ) (hr : 1 ≤ r) :
    c (r+2) = (piece (G 0 r) (Zone true 0)).card := by
  rw [c,incW true (show 1 ≤ r+1 by omega)]
  exact congrArg Finset.card ((fits true r hr).add hr)

#print axioms wideCount
#print axioms narrowCount
end Mosaic
