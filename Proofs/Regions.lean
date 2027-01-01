import Pieces

/-! A disjoint partition of the possible sources of an accepted edge.
The two outer strips of each wide sector are assigned to narrow sectors.
The excluded points are permanent holes from the single-seed proof. -/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def Inside (p : Point) := E p ∧ ¬ N p ∧ ¬ D p
def Upper (p : Point) := E p ∧ N p
def Lower (p : Point) := E p ∧ D p

theorem east_iff (p : Point) : E p ↔
    2 ≤ p.1 ∧ 3 ≤ p.1+2*p.2 ∧ -1 ≤ p.1-2*p.2 := by
  simp [E,Zone,T,dx,sy]; omega

theorem north_iff (p : Point) : N p ↔
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1 := by
  simp [N,Zone,T,dx,sy]; omega

theorem down_iff (p : Point) : D p ↔
    p.1+2*p.2 ≤ 4 ∧ -1 ≤ 2*p.1+p.2 ∧ 2 ≤ p.1-p.2 := by
  simp [D,Zone,T,dx,sy,F]; omega

theorem inside_iff (p : Point) : Inside p ↔
    5 ≤ p.1+2*p.2 ∧ 1 ≤ p.1-2*p.2 := by
  simp only [Inside,east_iff,north_iff,down_iff]; omega

theorem upper_iff (p : Point) : Upper p ↔
    2 ≤ p.1 ∧ -1 ≤ p.1-2*p.2 ∧ p.1-2*p.2 ≤ 0 := by
  simp only [Upper,east_iff,north_iff]; omega

theorem lower_iff (p : Point) : Lower p ↔
    3 ≤ p.1 ∧ 3 ≤ p.1+2*p.2 ∧ p.1+2*p.2 ≤ 4 := by
  simp only [Lower,east_iff,down_iff]; omega

theorem east_region {p} (a : E p) : Region true p := by
  rw [east_iff] at a
  simp [Region,A,B]
  omega

theorem cover_point (p : Point) :
    (Inside p ∨ Inside (J p) ∨ Inside (C p) ∨ Inside (K p) ∨
     N p ∨ N (C p) ∨ D p ∨ D (J p)) ∨ p = (1,0) ∨ J p = (1,0) := by
  simp only [inside_iff,north_iff,down_iff,J,C,K,Prod.ext_iff]
  by_cases a : p.1 ≤ p.2 <;> by_cases b : p.1+p.2 ≤ 0 <;> omega

theorem shot_point {t p q} (h : Shoot (S t) p q) : p ≠ (1,0) := by
  rintro rfl
  obtain ⟨u,n,_⟩ := h.1
  apply holeS t (1,0) (by decide) (by decide)
  exact (vertex_iff _ _).mpr ⟨u,by rw [n]; simp⟩

theorem cover_shot {t p q} (h : Shoot (S t) p q) :
    Inside p ∨ Inside (J p) ∨ Inside (C p) ∨ Inside (K p) ∨
    N p ∨ N (C p) ∨ D p ∨ D (J p) := by
  have sj : Single.Sym J := by simp [Single.Sym]
  exact (cover_point p).resolve_right (not_or.mpr ⟨shot_point h,shot_point (sj.shot (sj.stable _) h)⟩)
end Mosaic
