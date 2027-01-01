import Single

/-! Source-facing statement of the growth rule.

The public sequence below is a first difference of a cumulative graph using
only vertices introduced in the most recent round. This file connects it to
the alternate implementation which reconsiders every exposed tip.
-/
namespace Toothpicks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open Single TwoClocks AnalogPlus

/-- All proposals from the most recent generation. An old point cannot be
a new tip, even if it is touched by exactly one new edge. -/
def propose (past now : Finset Edge) : Finset Edge :=
  (vertices now \ vertices past).biUnion fun p =>
    let ns := neighbors now p
    if ns.card = 1 then
      ns.biUnion fun u =>
        (branchDirs (p.1-u.1,p.2-u.2)).toFinset.image fun b =>
          mkEdge p (p.1+b.1,p.2+b.2)
    else ∅

/-- A batch is an undirected set. First reject overlaps and crossings with
the old graph, then reject both diagonals in any simultaneous crossing. -/
def batch (past now : Finset Edge) : Finset Edge :=
  let free := (propose past now).filter fun e =>
    e ∉ now ∧ ¬(isDiag e = true ∧ oppDiag e ∈ now)
  free.filter fun e => ¬(isDiag e = true ∧ oppDiag e ∈ free)

/-- The graph after n rounds, with a single diagonal, using both ends. -/
def graph : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {mkEdge (0,0) (1,1)}
  | n+2 => graph (n+1) ∪ batch (graph n) (graph (n+1))

/-- The round-n increment, indexed from zero. -/
def a (n : ℕ) := (graph n).card - (graph (n-1)).card

theorem mem_propose (past now : Finset Edge) (e : Edge) :
    e ∈ propose past now ↔ ∃ p ∈ vertices now, p ∉ vertices past ∧ PropAt now p e := by
  simp only [propose,Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  · rintro ⟨p,⟨hp,hn⟩,h⟩
    split at h
    · exact ⟨p,hp,hn,by assumption,by
        simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using h⟩
    · simp at h
  · rintro ⟨p,hp,hn,c,w⟩
    exact ⟨p,⟨hp,hn⟩,by
      simpa only [c,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using w⟩

theorem agree (n : ℕ) : batch (S n) (S (n+1)) = addedEdges (S (n+1)) := by
  have eq : ((propose (S n) (S (n+1))).filter fun e =>
      e ∉ S (n+1) ∧ ¬(isDiag e = true ∧ oppDiag e ∈ S (n+1))) =
      freeCandidates (S (n+1)) := by
    ext e
    rw [Finset.mem_filter,mem_propose]
    constructor
    · rintro ⟨⟨p,_,_,hp⟩,ok⟩
      exact Finset.mem_filter.mpr ⟨raw_of_proposes hp,ok⟩
    · intro he
      obtain ⟨raw,ok⟩ := Finset.mem_filter.mp he
      obtain ⟨p,hp,w⟩ := (raw_witness _ _).mp raw
      exact ⟨⟨p,hp,(profile n).1 p e w he,w⟩,ok⟩
  unfold batch addedEdges
  rw [eq]

theorem same_graph (n : ℕ) : graph n = S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | t + 2 =>
      rw [graph,ih (t+1) (by omega),ih t (by omega),agree]
      rfl

theorem same_count (n : ℕ) : a n = Single.a n := by
  unfold a
  rw [same_graph,same_graph]
  match n with
  | 0 | 1 => decide +kernel
  | t + 2 =>
    have disj : Disjoint (S (t+1)) (addedEdges (S (t+1))) := by
      apply Finset.disjoint_left.mpr
      intro e old new
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp new).1).2.1 old
    rw [show t+2-1=t+1 by omega, nextS (t:=t+1) (by omega),step,Finset.card_union_of_disjoint disj,Single.a]
    omega

#print axioms same_count
end Toothpicks
