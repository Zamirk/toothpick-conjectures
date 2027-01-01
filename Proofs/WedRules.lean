import Plus

/-!
Independent wedge automata, using the common segment primitives in Base.
The active wedge conventions follow the narrow model in oeis-a194443
(@sturdy4days) and the wide model used in oeis-a194693 (@chikchikchak).
We point the wide seed east and translate the narrow seed by (-1,-1).
The auxiliary processes do not use any edges or counts of the plus process.
-/

namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus

/-- Narrow when m is true, wide when m is false. -/
def wedgeSeed (m : Bool) : Edge :=
  if m then mkEdge (-1,-1) (0,0) else mkEdge (0,0) (1,0)

/-- Source eligibility only. The other end of the proposed segment need
not satisfy the inequalities. In both sets of local coordinates (u,v),
the backward endpoint of the seed is (0,0) and stays fixed. -/
def eligible (m : Bool) (p : Point) : Bool :=
  if m then
    let u := p.1 + 1
    let v := p.2 + 1
    decide ((u,v) ≠ ((0,0) : Point) ∧ u ≤ 2*v ∧ v ≤ 2*u)
  else decide (p ≠ (0,0) ∧ 2 * |p.2| ≤ p.1)

def wedgeRaw (m : Bool) (H : Finset Edge) : Finset Edge :=
  (vertices H).biUnion fun p =>
    let ns := neighbors H p
    if ns.card = 1 ∧ eligible m p = true then
      ns.biUnion fun u =>
        (branchDirs (p.1-u.1,p.2-u.2)).toFinset.image fun b =>
          mkEdge p (p.1+b.1,p.2+b.2)
    else ∅

def wedgeFree (m : Bool) (H : Finset Edge) : Finset Edge :=
  (wedgeRaw m H).filter fun e =>
    e ∉ H ∧ ¬(isDiag e = true ∧ oppDiag e ∈ H)

def wedgeAdded (m : Bool) (H : Finset Edge) : Finset Edge :=
  let free := wedgeFree m H
  free.filter fun e => ¬(isDiag e = true ∧ oppDiag e ∈ free)

def wedge (m : Bool) : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {wedgeSeed m}
  | n+2 => wedge m (n+1) ∪ wedgeAdded m (wedge m (n+1))

/-- The round-n increment, indexed from zero. -/
def wedgeInc (m : Bool) (n : ℕ) :=
  (wedge m n).card - (wedge m (n-1)).card

/-- A194441 under the wide triangle convention. -/
def b := wedgeInc false

/-- A194443 under the narrow triangle convention. -/
def c := wedgeInc true

namespace Sector
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

theorem zone (m : Bool) (p : Point) : eligible m p = true ↔ Zone m 0 p := by
  cases m <;> simp [eligible, Zone, Prod.ext_iff, abs_eq_max_neg] <;> omega

theorem stepW (m : Bool) {n : ℕ} (hn : 1 ≤ n) :
    wedge m (n+1) = wedge m n ∪ wedgeAdded m (wedge m n) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem incW (m : Bool) {n : ℕ} (hn : 1 ≤ n) :
    wedgeInc m (n+1) = (wedgeAdded m (wedge m n)).card := by
  have dj : Disjoint (wedge m n) (wedgeAdded m (wedge m n)) := by
    apply Finset.disjoint_left.mpr
    intro e old new
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp new).1).2.1 old
  unfold wedgeInc
  rw [stepW m hn, Finset.card_union_of_disjoint dj, Nat.add_sub_cancel]
  omega

theorem raw {m : Bool} {H : Finset Edge} {e : Edge} :
    e ∈ wedgeRaw m H ↔ ∃ p q, e = mkEdge p q ∧ Zone m 0 p ∧ Arm H p q := by
  simp only [wedgeRaw,Finset.mem_biUnion]
  constructor
  · rintro ⟨p,_,h⟩
    split at h
    · rename_i huse
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at h
      obtain ⟨u,hu,d,hd,rfl⟩ := h
      obtain ⟨z,n⟩ := Finset.card_eq_one.mp huse.1
      rw [n, Finset.mem_singleton] at hu
      subst z
      refine ⟨p,_,rfl,(zone m p).mp huse.2,u,n,?_⟩
      simpa [Aim] using hd
    · simp at h
  · rintro ⟨p,q,rfl,hp,u,n,dir⟩
    have hu : u ∈ neighbors H p := by simp [n]
    refine ⟨p,(vertex_iff H p).mpr ⟨u,hu⟩,?_⟩
    rw [if_pos (And.intro (by simp [n] : (neighbors H p).card = 1) ((zone m p).mpr hp))]
    simp only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset]
    exact ⟨u,hu,_,dir,by simp⟩

theorem free {m : Bool} {H : Finset Edge} {e : Edge} (canon : ∀ a ∈ H, Canon a) :
    e ∈ wedgeFree m H ↔ ∃ p q, e = mkEdge p q ∧ Zone m 0 p ∧ Shoot H p q := by
  rw [wedgeFree, Finset.mem_filter, raw]
  constructor
  · rintro ⟨⟨p,q,rfl,hp,a⟩,_,s⟩
    exact ⟨p,q,rfl,hp,a,s⟩
  · rintro ⟨p,q,rfl,hp,a,s⟩
    refine ⟨⟨p,q,rfl,hp,a⟩,?_,s⟩
    intro old
    have hu := (neighbor_mk canon p q).mpr old
    obtain ⟨u,hn,dir⟩ := a
    rw [hn,Finset.mem_singleton] at hu
    subst q
    unfold Aim branchDirs at dir
    split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

end Sector
end Mosaic
