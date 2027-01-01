import Plus

/-! Single diagonal seed. Basic edge, parity and age facts adapted from
the AnalogPlus and TwoClocks libraries in PR 266994 (see Sources).
Their quarter-turn assumption is removed, as the seed is not rotation invariant. -/
namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

def S : ℕ → Finset Edge
  | 0 => ∅
  | 1 => {mkEdge (0,0) (1,1)}
  | n+2 => step (S (n+1))

def a : ℕ → ℕ
  | 0 => 0
  | 1 => (S 1).card
  | n+2 => (addedEdges (S (n+1))).card

theorem nextS {t : ℕ} (ht : 1 ≤ t) : S (t+1) = step (S t) := by
  cases t with
  | zero => omega
  | succ => rfl

theorem monoS {i j : ℕ} (h : i ≤ j) : S i ⊆ S j := by
  induction j,h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ t _ ih =>
    apply Finset.Subset.trans ih
    rcases t with _|t
    · exact Finset.empty_subset _
    · exact Finset.subset_union_left

theorem valid (t : ℕ) :
    True ∧ (∀ e ∈ S t, Canon e) ∧ (∀ e ∈ S t, UnitE e) := by
  induction t with
  | zero => simp [S]
  | succ t ih =>
    cases t with
    | zero => simp [S,Canon,UnitE,mkEdge,ptLe]
    | succ t =>
      refine ⟨trivial,?_,?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with h|h
        · exact ih.2.1 e h
        · exact raw_canon (added_raw h)
      · intro e he
        rcases Finset.mem_union.mp he with h|h
        · exact ih.2.2 e h
        · exact raw_unit ih.2.2 (added_raw h)

namespace NoRot

-- Keep only the two grid conditions. The rotation assumption in the
-- plus-sign argument does not hold for the single diagonal.
private abbrev Grid (s : Finset Edge) : Prop :=
  True ∧ (∀ e ∈ s, Canon e) ∧ (∀ e ∈ s, UnitE e)

private def color (v : Point) : ℤ := (v.1 + v.2) % 2
private def nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c

variable {s old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}

private theorem free_origin (inv : Grid s) (age : Age s old) (prof : Prof s old t c)
    (prop : PropAt s v e) (he : e ∈ freeCandidates s) :
    ∃ z, mkEdge v z = e ∧ v ∈ vertices s ∧ isDiag e = !t ∧
      color v = c ∧ color z = nextColor t c := by
  have fresh := age v e prop he
  obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
  obtain ⟨ht,hc⟩ := prof v fresh u hu
  have hu' := (neighbor_mk inv.2.1 v u).1 hu
  have turn := local_turn (inv.2.2 _ hu') hb
  simp only [ht,hc] at turn
  exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩

private theorem diag_source_color (inv : Grid s) (age : Age s old) (prof : Prof s old t c)
    (he : e ∈ freeCandidates s) (hd : isDiag e = true) : color e.1 = c := by
  obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
  obtain ⟨z,rfl,_,ht,hv,hz⟩ := NoRot.free_origin inv age prof hv he
  cases t <;> simp_all [nextColor]
  rcases mk_cases v z with h|h <;> simp_all

theorem free_eq_added (inv : Grid s) (age : Age s old) (prof : Prof s old t c) :
    addedEdges s = freeCandidates s := by
  ext e
  constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  intro he
  refine Finset.mem_filter.mpr ⟨he,?_⟩
  rintro ⟨hd,hcross⟩
  have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
  have hc := NoRot.diag_source_color inv age prof he hd
  have hc' := NoRot.diag_source_color inv age prof hcross (opposite_is_diagonal hd)
  exact opposite_changes_color hu hd (hc'.trans hc.symm)

theorem next_profile (inv : Grid s) (age : Age s old) (prof : Prof s old t c) :
    Prof (step s) s (!t) (nextColor t c) := by
  intro p hp q hq
  obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
  rcases Finset.mem_union.mp he with he|he
  · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
  have hfree := (Finset.mem_filter.mp he).1
  obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
  obtain ⟨z,rfl,hv,ht,_,hz⟩ := NoRot.free_origin inv age prof hv hfree
  rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
    rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
    | exact False.elim (hp hv)
    | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩

end NoRot

theorem profile (t : ℕ) : Age (S (t+1)) (S t) ∧
    ∃ c, Prof (S (t+1)) (S t) (decide (t%2 = 0)) c := by
  induction t with
  | zero =>
    refine ⟨fun p _ _ _ => by simp [S,vertices], 0, ?_⟩
    intro p _ u hu
    have e := (neighbor_mk (valid 1).2.1 p u).mp hu
    change mkEdge p u ∈ ({mkEdge (0,0) (1,1)} : Finset Edge) at e
    rcases in_mk_edge (Finset.mem_singleton.mp e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t ih =>
    obtain ⟨age,c,pf⟩ := ih
    refine ⟨fresh_step (NoRot.free_eq_added (valid _) age pf),(if decide (t%2=0) then (c+1)%2 else c),?_⟩
    have a1 := NoRot.next_profile (valid _) age pf
    rw [show decide ((t+1)%2=0) = (!decide (t%2=0)) by by_cases h : t%2=0 <;> simp [h] <;> omega]
    exact a1

theorem allFree (t : ℕ) : addedEdges (S t) = freeCandidates (S t) := by
  cases t with
  | zero => decide +kernel
  | succ t =>
    obtain ⟨age,c,pf⟩ := profile t
    exact NoRot.free_eq_added (valid _) age pf

theorem shotFree {t : ℕ} {p q : Point} (h : Shoot (S t) p q) :
    mkEdge p q ∈ freeCandidates (S t) := by
  refine Finset.mem_filter.mpr ⟨raw_of_proposes h.1.prop,?_,h.2⟩
  intro old
  have hu := (neighbor_mk (valid t).2.1 _ _).mpr old
  obtain ⟨u,hn,dir⟩ := h.1
  rw [hn,Finset.mem_singleton] at hu
  subst q
  unfold Aim branchDirs at dir
  split_ifs at dir <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dir <;> omega

theorem add_iff {t : ℕ} {p q : Point} :
    mkEdge p q ∈ addedEdges (S t) ↔ Shoot (S t) p q ∨ Shoot (S t) q p := by
  constructor
  · intro h
    obtain ⟨u,v,eq,k⟩ := shoots h
    rcases in_mk_edge eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl k
    · exact .inr k
  · rw [allFree]
    rintro (h|h)
    · exact shotFree h
    · rw [mk_swap]; exact shotFree h

def Near (p q : Point) :=
  -1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1 ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1

theorem edgeNear {p q : Point} {t : ℕ} (h : mkEdge p q ∈ S t) : Near p q :=
  unit_neighbor (valid t).2.2 ((neighbor_mk (valid t).2.1 p q).mpr h)

theorem plan {t : ℕ} {p q : Point} (h : mkEdge p q ∈ S t) : Clear (S t) p q := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|(_|t)
    · exact absurd h (Finset.notMem_empty _)
    · have check : ∀ e ∈ S 1, ¬(isDiag e = true ∧ oppDiag e ∈ S 1) := by decide +kernel
      exact check _ h
    rw [nextS (by omega)] at h ⊢
    intro hc
    obtain ⟨diag,opp⟩ := hc
    rcases Finset.mem_union.mp h with a|a
    · rcases Finset.mem_union.mp opp with b|b
      · exact ih _ (by omega) a ⟨diag,b⟩
      · apply (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2.2
        rw [opp_mk,opp_mk]
        refine ⟨?_,a⟩
        simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at diag ⊢
        exact ⟨diag.1,Ne.symm diag.2⟩
    · rcases Finset.mem_union.mp opp with b|b
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).2.2 ⟨diag,b⟩
      · exact (Finset.mem_filter.mp a).2 ⟨diag,(Finset.mem_filter.mp b).1⟩
end Single
