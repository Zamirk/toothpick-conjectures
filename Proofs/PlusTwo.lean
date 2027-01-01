import Plus

/-!
Two steps after a dyadic time in the axial plus process.

The prior results about the plus seed, including `plusTips`, are imported
from the A194435 comparison in PR 266994 by DoyeonKim3604. This extension
describes the four tips strictly inside the southeast sector. It uses
PlusShell as a premise, with no numerical data about the plus process.
-/

namespace TwoClocks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open AnalogPlus

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def InnerTwo (d : ℕ) (p u : Point) : Prop :=
  let D : ℤ := d
  let m := D / 2
  ((p.1 = D+1 ∨ p.1 = D-1) ∧ p.2 = -m-2 ∧ u.1 = D ∧ u.2 = -m-1) ∨
  ((p.2 = -D-1 ∨ p.2 = -D+1) ∧ p.1 = m+2 ∧ u.2 = -D ∧ u.1 = m+1)

private theorem edgeVertex {t : ℕ} {p u : Point} (h : mkEdge p u ∈ G 0 t) :
    p ∈ vertices (G 0 t) :=
  (vertex_iff _ _).mpr ⟨u, (neighbor_mk (inv 0 t).2.1 _ _).mpr h⟩

private theorem shotVertex {t : ℕ} {p u : Point} (h : Shoot (G 0 t) p u) :
    p ∈ vertices (G 0 t) := by
  obtain ⟨a,hs,_⟩ := h.1
  exact (vertex_iff _ _).mpr ⟨a, by rw [hs]; simp⟩

/-- At a previously unoccupied vertex, neighbors after one step are exactly
    the sources of accepted proposals arriving there. -/
private theorem birth {t : ℕ} {p u : Point} (ht : 1 ≤ t)
    (old : p ∉ vertices (G 0 t)) :
    u ∈ neighbors (G 0 (t+1)) p ↔ Shoot (G 0 t) u p := by
  rw [neighbor_mk (inv 0 _).2.1, nextG ht, step, Finset.mem_union, shots]
  exact ⟨fun h => h.elim (fun e => (old (edgeVertex e)).elim)
    (fun s => s.resolve_left fun z => old (shotVertex z)), fun s => .inr (.inr s)⟩

private theorem uniqueBirth {t : ℕ} {p u : Point} (ht : 1 ≤ t)
    (old : p ∉ vertices (G 0 t)) (s : Shoot (G 0 t) u p)
    (h : ∀ v, Shoot (G 0 t) v p → v = u) : Fresh 0 (t+1) p u := by
  refine ⟨by rwa [Nat.add_sub_cancel], ?_⟩
  ext v
  rw [birth ht old, Finset.mem_singleton]
  exact ⟨h v, fun e => e.symm ▸ s⟩

/-- At time t, the largest possible x-y is t + floor(t/2). -/
private theorem southeastSpeed (t : ℕ) (p : Point) (h : p ∈ vertices (G 0 t)) :
    p.1 - p.2 ≤ (t:ℤ) + (t:ℤ)/2 := by
  induction t generalizing p with
  | zero => exact absurd h (by simp [G, structureAt, vertices])
  | succ t ih =>
    by_cases hz : t = 0
    · subst t
      have check : ∀ v ∈ vertices (G 0 1), v.1 - v.2 ≤ 1 := by decide +kernel
      exact check p h
    by_cases old : p ∈ vertices (G 0 t)
    · have := ih p old
      omega
    obtain ⟨u,hu⟩ := (vertex_iff _ _).mp h
    have s := (birth (by omega) old).mp hu
    have ub := ih u (shotVertex s)
    have dist := nearShot (by omega) s
    by_cases ev : (t+1)%2 = 0
    · omega
    have prof : Prof (G 0 (t+1)) (G 0 t) (decide ((t+1)%2 = 0))
        ((((t+1+1)/2 : ℕ) : ℤ) % 2) := by
      rw [G0]
      exact stage_profile (t+1) (by omega)
    have orient := (prof p old u hu).1
    simp [ev, diag_mk] at orient
    omega

/-- The only possible southeast arrivals at d+1, with their sources. -/
private def PlusOneStep (d : ℕ) (p u : Point) : Prop :=
  let D : ℤ := d
  let m := D / 2
  (u.1 = D ∧ u.2 = -m ∧ ((p.1 = D+1 ∧ p.2 = -m) ∨ (p.1 = D ∧ p.2 = -m-1))) ∨
  (u.1 = m ∧ u.2 = -D ∧ ((p.1 = m ∧ p.2 = -D-1) ∨ (p.1 = m+1 ∧ p.2 = -D)))

private theorem firstShots (shell : PlusShell) {k d : ℕ} (eq : d = 2^k)
    (hk : 3 ≤ k) (hd : 8 ≤ d) {p u : Point} (x : 0 ≤ p.1) (y : p.2 ≤ 0)
    (s : Shoot (G 0 d) u p) : PlusOneStep d p u := by
  have he : d%2 = 0 := eq ▸ powerEven (by omega : 1 ≤ k)
  have lim := nearShot (by omega) s
  obtain ⟨v,f,dir⟩ := shooterNew (by omega) s
  have tip := plusTips shell eq (by omega) (by omega) f
  have cases : u = F (beam 0 d) ∨ u = F (J (beam 0 d)) := by
    simp [F, J, beam, Prod.ext_iff]
    omega
  have cfg : (u.1=d ∧ u.2= -((d:ℤ)/2) ∧ v.1=(d:ℤ)-1 ∧ v.2= -((d:ℤ)/2)+1) ∨
             (u.1=(d:ℤ)/2 ∧ u.2= -(d:ℤ) ∧ v.1=(d:ℤ)/2-1 ∧ v.2= -(d:ℤ)+1) := by
    have nn := f.2
    have rr := ray (d:=0) (by omega) d (by omega)
    have ff : Function.Involutive F := by intro z; simp [F]
    have jj : Function.Involutive J := by intro z; simp [J]
    rcases cases with a | a
    · rw [a, singleMove (symF 0 d) ff rr, Finset.singleton_inj] at nn
      rw [a, ← nn]
      simp [F,beam]; omega
    · rw [a, singleMove (symF 0 d) ff (singleMove (symJ 0 d) jj rr),
          Finset.singleton_inj] at nn
      rw [a, ← nn]
      simp [F,J,beam]; omega
  unfold PlusOneStep
  unfold Aim branchDirs at dir
  split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

private theorem innerShots (shell : PlusShell) {k d : ℕ} (eq : d = 2^k)
    (hk : 3 ≤ k) (hd : 8 ≤ d) {p u : Point}
    (ha : p.1 + 2*p.2 ≤ -1) (hb : 2*p.1 + p.2 ≥ 1)
    (s : Shoot (G 0 (d+1)) u p) : InnerTwo d p u := by
  have he : d%2 = 0 := eq ▸ powerEven (by omega : 1 ≤ k)
  have lim := nearShot (by omega) s
  obtain ⟨v,f,dir⟩ := shooterNew (by omega) s
  have one := firstShots shell eq hk hd (by omega) (by omega) (f.shooting (by omega))
  unfold PlusOneStep at one
  unfold InnerTwo
  unfold Aim branchDirs at dir
  split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

/-- The two inner targets with smaller x-y still lie beyond stage d.
    Their only possible conflict at d+1 is excluded by firstShots. -/
private theorem innerNew (shell : PlusShell) {k d : ℕ} (eq : d = 2^k)
    (hk : 3 ≤ k) (hd : 8 ≤ d) {p u : Point}
    (h : InnerTwo d p u) : p ∉ vertices (G 0 (d+1)) := by
  unfold InnerTwo at h
  have old : p ∉ vertices (G 0 d) := by
    intro hp
    have := southeastSpeed d p hp
    omega
  intro hp
  obtain ⟨z,hz⟩ := (vertex_iff _ _).mp hp
  have one := firstShots shell eq hk hd (by omega) (by omega) ((birth (by omega) old).mp hz)
  unfold PlusOneStep at one
  omega

private theorem firstInner (shell : PlusShell) {k d : ℕ} (eq : d = 2^k)
    (hk : 3 ≤ k) (hd : 8 ≤ d) :
    Fresh 0 (d+1) (d,-((d:ℤ)/2)-1) (d,-((d:ℤ)/2)) := by
  have he : d%2 = 0 := eq ▸ powerEven (by omega : 1 ≤ k)
  apply uniqueBirth (t:=d) (by omega)
  · intro hp
    have := southeastSpeed d _ hp
    dsimp at this; omega
  · have ff : Function.Involutive F := by intro z; simp [F]
    have rr := singleMove (symF 0 d) ff (ray (d:=0) (by omega) d (by omega))
    simp only [F,beam,add_zero] at rr
    refine ⟨⟨_,rr,?_⟩,?_⟩
    · unfold Aim branchDirs
      dsimp
      split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega
    · rintro ⟨diag,_⟩
      simp [diag_mk] at diag
  · intro v sh
    have one := firstShots shell eq hk hd (by dsimp;omega) (by dsimp;omega) sh
    unfold PlusOneStep at one
    apply Prod.ext <;> dsimp at one ⊢ <;> omega

private theorem innerArm (shell : PlusShell) {k d : ℕ} (eq : d = 2^k)
    (hk : 3 ≤ k) (hd : 8 ≤ d) {p u : Point} (h : InnerTwo d p u) :
    Arm (G 0 (d+1)) u p := by
  have fr := firstInner shell eq hk hd
  unfold InnerTwo at h
  rcases h with h | h
  · have a : u = ((d:ℤ),-((d:ℤ)/2)-1) := Prod.ext h.2.2.1 h.2.2.2
    rw [a]
    refine ⟨_,fr.2,?_⟩
    simp [Aim,branchDirs]
    omega
  · have a : u = ((d:ℤ)/2+1,-(d:ℤ)) := Prod.ext h.2.2.2 h.2.2.1
    have ff : Function.Involutive F := by intro z; simp [F]
    have jj : Function.Involutive J := by intro z; simp [J]
    have mir := ((fr.moveTo (symF 0) ff).moveTo (symJ 0) jj).moveTo (symF 0) ff
    simp only [F,J,neg_sub,neg_neg,sub_neg_eq_add] at mir
    have a' : u = (1 + (d:ℤ)/2,-(d:ℤ)) := by rw [a, add_comm ((d:ℤ)/2)]
    rw [a']
    refine ⟨_,mir.2,?_⟩
    unfold Aim branchDirs
    dsimp
    split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega

/-- A crossing diagonal would have a vertex beyond the old reach. -/
private theorem innerClear {d : ℕ} (he : d%2 = 0) {p u : Point}
    (h : InnerTwo d p u) : Clear (G 0 (d+1)) u p := by
  rintro ⟨_,opp⟩
  rw [opp_mk] at opp
  have a := southeastSpeed _ _ (edgeVertex opp)
  rw [mk_swap] at opp
  have b := southeastSpeed _ _ (edgeVertex opp)
  unfold InnerTwo at h
  dsimp at a b
  omega

/-- Complete fresh-tip classification inside the southeast sector. -/
theorem plusTwo (shell : PlusShell) {k d : ℕ} (eq : d = 2^k) (hk : 3 ≤ k)
    (p u : Point) (ha : p.1 + 2*p.2 ≤ -1) (hb : 2*p.1 + p.2 ≥ 1) :
    Fresh 0 (d+2) p u ↔ InnerTwo d p u := by
  have hd : 8 ≤ d := by
    rw [eq]
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have he : d%2 = 0 := eq ▸ powerEven (by omega : 1 ≤ k)
  constructor
  · intro h
    exact innerShots shell eq hk hd ha hb (h.shooting (by omega))
  · intro h
    apply uniqueBirth (by omega) (innerNew shell eq hk hd h)
      ⟨innerArm shell eq hk hd h,innerClear he h⟩
    intro v s
    have hv := innerShots shell eq hk hd ha hb s
    unfold InnerTwo at h hv
    apply Prod.ext <;> omega

end TwoClocks
