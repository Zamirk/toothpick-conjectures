import Transfer
open OMA.S_oeis_a194435

namespace Single

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

-- These pairs are directed (tip, predecessor), before canonicalization.
private def turn (t : Point × Point) : Point × Point :=
  ((t.1.2,t.1.1),(t.2.2,t.2.1))

private def half (t : Point × Point) : Point × Point :=
  ((1-t.1.1,1-t.1.2),(1-t.2.1,1-t.2.2))

private def tips (m : ℤ) : Finset (Point × Point) :=
  let a := ((2*m+1,m+1),(2*m,m))
  let b := ((2*m+1,1-m),(2*m,2-m))
  let c := ((2*m,-m),(2*m-1,1-m))
  let d := ((2*m-2,-m),(2*m-1,1-m))
  {a,b,c,d,turn a,turn b,turn c,turn d,half a,half b,half c,half d,
    turn (half a),turn (half b),turn (half c),turn (half d)}

private theorem mem_tips (p u : Point) (m : ℤ) : (p,u) ∈ tips m ↔ Sixteen m p u := by
  have ht (x y : Point × Point) : x = turn y ↔ turn x = y :=
    ⟨fun h => by rw [h]; rfl, fun h => by rw [← h]; rfl⟩
  have hh (x y : Point × Point) : x = half y ↔ half x = y := by
    have hh' (z : Point × Point) : half (half z) = z := by simp [half]
    exact ⟨fun h => by rw [h,hh'], fun h => by rw [← h,hh']⟩
  simp only [tips, Finset.mem_insert, Finset.mem_singleton, ht, hh]
  simp only [turn, half, Prod.mk.injEq, Sixteen, Four, or_assoc]

private theorem ntips (m : ℤ) (hm : 4 ≤ m) : (tips m).card = 16 := by
  simp (disch := simp [half,turn,Prod.mk.injEq] <;> omega)
    only [tips, Finset.card_insert_of_notMem, Finset.card_singleton]

private theorem direction {m : ℤ} {p u : Point} (h : Sixteen m p u) :
    (p.1+p.2)%2 = m%2 ∧
    (p.1-u.1 = 1 ∨ p.1-u.1 = -1) ∧ (p.2-u.2 = 1 ∨ p.2-u.2 = -1) := by
  rcases h with h | h | h | h <;>
    rcases h with ⟨hp,hu⟩ | ⟨hp,hu⟩ | ⟨hp,hu⟩ | ⟨hp,hu⟩ <;>
    simp only [Prod.ext_iff] at hp hu <;> omega

private def dest (p u : Point) (b : Bool) : Point :=
  if b then (p.1+(p.1-u.1), p.2) else (p.1, p.2+(p.2-u.2))

private theorem arms {m : ℤ} {p u : Point} (h : Sixteen m p u) (q : Point) :
    (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) ↔
    ∃ b, q = dest p u b := by
  obtain ⟨_,hx,hy⟩ := direction h
  have dx : p.1-u.1 ≠ 0 := by omega
  have dy : p.2-u.2 ≠ 0 := by omega
  simp [branchDirs, dx, dy, Bool.exists_bool, dest, Prod.ext_iff]
  omega

private theorem targetParity {m : ℤ} {p u : Point} (h : Sixteen m p u) (b : Bool) :
    ((dest p u b).1 + (dest p u b).2)%2 ≠ m%2 := by
  obtain ⟨hs,hx,hy⟩ := direction h
  cases b <;> simp only [dest, if_true, Bool.false_eq_true, if_false] <;> omega


private theorem raw {S : Finset Edge} {e : Edge} :
    e ∈ rawCandidates S ↔ ∃ p u q : Point, neighbors S p = {u} ∧
    (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q = e := by
  unfold rawCandidates
  constructor
  · intro h
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp h
    dsimp only at h
    split_ifs at h with hc
    · obtain ⟨u,hn⟩ := Finset.card_eq_one.mp hc
      simp only [hn, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
        Finset.mem_image, List.mem_toFinset] at h
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := h
      exact ⟨p,u,(p.1+a,p.2+b),hn,by simpa using hab,rfl⟩
    · simp at h
  · rintro ⟨p,u,q,hn,hdir,rfl⟩
    have hu : u ∈ neighbors S p := by simp [hn]
    obtain ⟨f,hf,_⟩ := Finset.mem_image.mp hu
    obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_biUnion.mpr ⟨p,?_,?_⟩
    · exact Finset.mem_biUnion.mpr ⟨f,hf,by simpa [eq_comm] using hp⟩
    · simp only [hn, Finset.card_singleton, if_true, Finset.mem_biUnion,
        Finset.mem_singleton, exists_eq_left, Finset.mem_image, List.mem_toFinset]
      exact ⟨_,hdir,by simp⟩

private theorem present {p q : Point} {S : Finset Edge} (h : mkEdge p q ∈ S) :
    q ∈ neighbors S p := by
  refine Finset.mem_image.mpr ⟨mkEdge p q, Finset.mem_filter.mpr ⟨h,?_⟩, ?_⟩
  · unfold mkEdge
    split <;> simp
  · unfold mkEdge
    split <;> simp
    intro he
    exact he.symm

private theorem add_arm {p u : Point} {S : Finset Edge} {m : ℤ}
    (h : Sixteen m p u) (hn : neighbors S p = {u}) (b : Bool) :
    mkEdge p (dest p u b) ∈ addedEdges S := by
  have hr : mkEdge p (dest p u b) ∈ rawCandidates S :=
    raw.mpr ⟨p,u,_,hn,(arms h _).mpr ⟨b,rfl⟩,rfl⟩
  have hf : mkEdge p (dest p u b) ∉ S := by
    intro he
    have eq := present he
    rw [hn,Finset.mem_singleton] at eq
    obtain ⟨_,hx,hy⟩ := direction h
    cases b <;> simp [dest, Prod.ext_iff] at eq <;> omega
  have ha : isDiag (mkEdge p (dest p u b)) = false := by
    unfold mkEdge
    split <;> cases b <;> simp [dest,isDiag]
  simp [addedEdges, freeCandidates, hr, hf, ha]

private def emit (t : (Point × Point) × Bool) : Edge :=
  mkEdge t.1.1 (dest t.1.1 t.1.2 t.2)

private def inputs (m : ℤ) := tips m ×ˢ ({false,true} : Finset Bool)

private theorem domain (m : ℤ) (p u : Point) (b : Bool) :
    ((p,u),b) ∈ inputs m ↔ Sixteen m p u := by
  cases b <;> simp [inputs,mem_tips]

private theorem oriented {p q p' q' : Point}
    (diff : (p.1+p.2)%2 ≠ (q'.1+q'.2)%2)
    (h : mkEdge p q = mkEdge p' q') : p = p' ∧ q = q' := by
  unfold mkEdge at h
  split_ifs at h
  · exact Prod.mk.inj h
  · exact absurd (by rw [(Prod.mk.inj h).1]) diff
  · exact absurd (by rw [(Prod.mk.inj h).2]) diff
  · exact And.symm (Prod.mk.inj h)

private theorem input_card (m : ℤ) (hm : 4 ≤ m) : (inputs m).card = 32 := by
  rw [inputs,Finset.card_product,ntips m hm]
  decide

private theorem index_eq {p u p' u' : Point} {b b' : Bool} {m : ℤ}
    (h : Sixteen m p u) (h' : Sixteen m p' u') (uniq : p = p' → u = u')
    (he : mkEdge p (dest p u b) = mkEdge p' (dest p' u' b')) :
    ((p,u),b) = ((p',u'),b') := by
  have diff : (p.1+p.2)%2 ≠ ((dest p' u' b').1+(dest p' u' b').2)%2 := by
    rw [(direction h).1]
    exact Ne.symm (targetParity h' b')
  obtain ⟨hp,heq⟩ := oriented diff he
  have hu := uniq hp
  subst p'
  subst u'
  obtain ⟨_,hx,hy⟩ := direction h
  cases b <;> cases b' <;> simp [dest,Prod.mk.injEq] at heq ⊢ <;> omega

private theorem inj_emit {m : ℤ} {S : Finset Edge} {D : Finset ((Point × Point) × Bool)}
    (memD : ∀ p u b, ((p,u),b) ∈ D ↔ Sixteen m p u)
    (unique : ∀ p u, Sixteen m p u → neighbors S p = {u}) :
    Set.InjOn emit ↑D := by
  intro w hw z hz he
  have h := (memD w.1.1 w.1.2 w.2).mp hw
  have h' := (memD z.1.1 z.1.2 z.2).mp hz
  refine index_eq (b := w.2) (b' := z.2) h h' ?_ he
  intro hp
  have hn := unique _ _ h
  rw [hp] at hn
  exact Finset.singleton_inj.mp (hn.symm.trans (unique _ _ h'))

private theorem feasible {S : Finset Edge} {e : Edge} (he : e ∈ addedEdges S) :
    e ∈ freeCandidates S ∧ ∃ p u q : Point, neighbors S p = {u} ∧
    (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) ∧ mkEdge p q = e := by
  have hf : e ∈ freeCandidates S := (Finset.mem_filter.mp he).1
  exact ⟨hf, (raw (S := S) (e := e)).mp (Finset.mem_filter.mp hf).1⟩

private theorem accepted {m : ℤ} {S : Finset Edge} {D : Finset ((Point × Point) × Bool)}
    (memD : ∀ p u b, ((p,u),b) ∈ D ↔ Sixteen m p u) (w : (Point × Point) × Bool)
    (unique : ∀ p u, Sixteen m p u → neighbors S p = {u})
    (hw : w ∈ D) : emit w ∈ addedEdges S := by
  have h := (memD w.1.1 w.1.2 w.2).mp hw
  exact add_arm h (unique _ _ h) w.2

/-- Every feasible proposal comes from one of the fresh tips. Each tip emits
two axial segments. Their opposite ends have the other parity, so distinct
sources cannot name the same segment in reverse. -/
private theorem count_aux (S old : Finset Edge) (m : ℤ)
    (D : Finset ((Point × Point) × Bool))
    (memD : ∀ p u b, ((p,u),b) ∈ D ↔ Sixteen m p u) (size : D.card = 32)
    (fresh : ∀ p u : Point, (p ∉ vertices old ∧ neighbors S p = {u}) ↔ Sixteen m p u)
    (age : ∀ p u : Point, neighbors S p = {u} → ∀ q : Point,
      (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) →
      mkEdge p q ∈ freeCandidates S → p ∉ vertices old) :
    (addedEdges S).card = 32 := by
  have unique : ∀ p u, Sixteen m p u → neighbors S p = {u} :=
    fun p u h => ((fresh p u).mpr h).2
  have out : addedEdges S = D.image emit := by
    refine Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩
    · have h := feasible he
      refine Finset.mem_image.mpr ?_
      refine h.2.elim fun p hu => hu.elim fun u hq => hq.elim fun q hdir => ?_
      have heq : mkEdge p q = e := hdir.2.2
      have hf : mkEdge p q ∈ freeCandidates S := by rw [heq]; exact h.1
      have t := (fresh p u).mp ⟨age p u hdir.1 q hdir.2.1 hf,hdir.1⟩
      refine ((arms t q).mp hdir.2.1).elim fun b hb => ?_
      rw [hb] at heq
      exact ⟨((p,u),b),(memD p u b).mpr t,heq⟩
    · refine (Finset.mem_image.mp he).elim fun w hw => ?_
      rw [← hw.2]
      exact accepted memD w unique hw.1
  exact (congrArg Finset.card out).trans
    ((Finset.card_image_of_injOn (inj_emit memD unique)).trans size)

theorem count (S old : Finset Edge) (m : ℤ) (hm : 4 ≤ m)
    (fresh : ∀ p u : Point, (p ∉ vertices old ∧ neighbors S p = {u}) ↔ Sixteen m p u)
    (age : ∀ p u : Point, neighbors S p = {u} → ∀ q : Point,
      (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) →
      mkEdge p q ∈ freeCandidates S → p ∉ vertices old) :
    (addedEdges S).card = 32 :=
  count_aux S old m (inputs m) (domain m) (input_card m hm) fresh age

end Single

#print axioms Single.count
