import Pieces

/-!
For a shot we track its source, even though its edge is undirected.
Map both endpoints and canonicalize again. This transports the entire
set of edges from a specified region, including reciprocal proposals.
-/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private def sendEdge (f : Point → Point) (e : Edge) : Edge :=
  mkEdge (f e.1) (f e.2)

private theorem sendEdge_mk (f : Point → Point) (p q : Point) :
    sendEdge f (mkEdge p q) = mkEdge (f p) (f q) := by
  rcases mk_cases p q with h|h <;> rw [h] <;> unfold sendEdge
  · rfl
  · exact mk_swap _ _

theorem pieceTransfer {t u : ℕ} {r s : Point → Prop} (f g : Point → Point)
    (gf : ∀ p, g (f p) = p) (fg : ∀ p, f (g p) = p)
    (h : ∀ p q, r p ∧ Shoot (S t) p q ↔ s (f p) ∧ Shoot (G 0 u) (f p) (f q)) :
    (piece (S t) r).card = (piece (G 0 u) s).card := by
  refine Finset.card_bij' (fun e _ => sendEdge f e) (fun e _ => sendEdge g e) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨_,p,q,rfl,hp,hs⟩ := mem_piece.mp he
    obtain ⟨a,b⟩ := (h p q).mp ⟨hp,hs⟩
    rw [sendEdge_mk]
    exact mem_piece.mpr ⟨b.added,_,_,rfl,a,b⟩
  · intro e he
    obtain ⟨_,p,q,rfl,hp,hs⟩ := mem_piece.mp he
    have hh := h (g p) (g q)
    rw [fg,fg] at hh
    obtain ⟨a,b⟩ := hh.mpr ⟨hp,hs⟩
    rw [sendEdge_mk]
    exact mem_piece.mpr ⟨add_iff.mpr (.inl b),_,_,rfl,a,b⟩
  · intro e he
    obtain ⟨_,p,q,rfl,_⟩ := mem_piece.mp he
    rw [sendEdge_mk,sendEdge_mk,gf,gf]
  · intro e he
    obtain ⟨_,p,q,rfl,_⟩ := mem_piece.mp he
    rw [sendEdge_mk,sendEdge_mk,fg,fg]

private theorem upperCard (m : Bool) (t : ℕ) (ht : 3 ≤ t) :
    (piece (S t) (fun p => Zone m 0 (T true p))).card =
    (piece (G 0 (t-1)) (Zone m 0)).card := by
  apply pieceTransfer (T true) (U true) (ut true) (tu true)
  intro p q
  refine and_congr_right fun hp => ?_
  have h : Region true p := by
    cases m <;> simp [Zone,T,dx,sy,Region,A,B] at hp ⊢ <;> omega
  exact shot (by omega) (matchesAll true t (by omega)) h q

theorem eastCard (t : ℕ) (ht : 3 ≤ t) :
    (piece (S t) E).card = (piece (G 0 (t-1)) (Zone false 0)).card :=
  upperCard false t ht

theorem northCard (t : ℕ) (ht : 3 ≤ t) :
    (piece (S t) N).card = (piece (G 0 (t-1)) (Zone true 0)).card :=
  upperCard true t ht

private theorem flipAim {p u q : Point} (h : Aim p u q) : Aim (F p) (F u) (F q) := by
  have hh : F (q.1-p.1,q.2-p.2) ∈ branchDirs (F (p.1-u.1,p.2-u.2)) :=
    dirs_mirror true _ _ h
  simpa only [Aim,F,neg_sub,neg_sub_neg] using hh

private theorem flipShot {t : ℕ} {p q : Point} (h : Shoot (G 0 t) p q) :
    Shoot (G 0 t) (F p) (F q) := by
  obtain ⟨⟨u,n,d⟩,s⟩ := h
  have hf : Function.Involutive F := Wall.inv (.inr (.inl rfl))
  refine ⟨⟨_,singleMove (symF 0 t) hf n,flipAim d⟩,?_⟩
  rintro ⟨hd,ho⟩
  apply s
  rw [opp_mk] at ho
  rw [opp_mk]
  have h' := move (symF 0 t) ho
  constructor
  · simpa [diag_mk,F] using hd
  · simpa [F] using h'

private theorem flip_iff {t : ℕ} {p q : Point} :
    Shoot (G 0 t) p q ↔ Shoot (G 0 t) (F p) (F q) := by
  refine ⟨flipShot,fun h => ?_⟩
  simpa only [Wall.inv (f:=F) (.inr (.inl rfl)) _] using flipShot h

/-! The backwards translation of the lower wedge would bring some early
sources too close to the center of the original seed. We show that none of
these sources is active at plus age at least four. -/

private theorem oldAt {i j : ℕ} (h : i ≤ j) :
    vertices (G 0 i) ⊆ vertices (G 0 j) := by
  intro p hp
  obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨e,grow h 0 he,hp⟩

private def central : Finset Point :=
  {(0,0),(0,1),(1,0),(1,2),(2,1),(2,2),(3,1),(1,3)}

private theorem central_old : central ⊆ vertices (G 0 3) := by
  decide +kernel

private theorem central_low {p : Point} (z : Zone true 0 p) (h : p.1+p.2 < 5) :
    p ∈ central ∨ p = (1,1) := by
  simp [central,Zone,Prod.ext_iff] at z ⊢
  omega

private theorem entering {p : Point} (a : Near p (1,1)) :
    p ∈ central ∨ p = (1,1) ∨
    isDiag (mkEdge p (1,1)) = true ∧ oppDiag (mkEdge p (1,1)) ∈ G 0 3 := by
  have b : p ∈ central ∨ p = (1,1) ∨ p = (0,2) ∨ p = (2,0) := by
    simp [central,Prod.ext_iff,Near] at a ⊢
    omega
  rcases b with b|b|rfl|rfl
  · exact .inl b
  · exact .inr (.inl b)
  · right; right; decide +kernel
  · right; right; decide +kernel

private theorem corner_fresh {t : ℕ} (ht : 3 ≤ t) (u : Point) :
    ¬Fresh 0 (t+1) (1,1) u := by
  intro h
  by_cases a : t = 3
  · subst t
    have e : (1,1) ∉ vertices (G 0 4) := by decide +kernel
    exact e ((vertex_iff _ _).mpr ⟨u,by rw [h.2]; simp⟩)
  have f := Fresh.shooting (by omega) h
  obtain ⟨v,j,_⟩ := shooterNew (by omega) f
  rcases entering (p:=u) (nearShot (by omega) f) with c|rfl|⟨d,o⟩
  · exact j.1 (oldAt (by omega) (central_old c))
  · have old := h.1
    rw [Nat.add_sub_cancel] at old
    exact old ((vertex_iff _ _).mpr ⟨v,by rw [j.2];simp⟩)
  · exact f.2 ⟨d,grow ht 0 o⟩

theorem zoneHigh {t : ℕ} (ht : 3 ≤ t) {p q : Point} (hp : Zone true 0 p)
    (s : Shoot (G 0 (t+1)) p q) : 5 ≤ p.1+p.2 := by
  by_contra! h
  obtain ⟨u,j,_⟩ := shooterNew (by omega) s
  rcases central_low hp h with c|rfl
  · exact j.1 (oldAt (by omega) (central_old c))
  · exact corner_fresh ht u j

theorem downCard (t : ℕ) (ht : 3 ≤ t) :
    (piece (S t) D).card = (piece (G 0 (t+1)) (Zone true 0)).card := by
  have hf : Function.Involutive F := Wall.inv (.inr (.inl rfl))
  apply pieceTransfer (fun p => F (T false p)) (fun p => U false (F p))
    (fun p => by simp only [hf _,ut]) (fun p => by simp only [tu,hf _])
  intro p q
  have reg : D p → Region false p := by
    simp [D,Region,A,B,T,dx,sy,Zone,F]
    omega
  constructor
  · rintro ⟨hp,s⟩
    exact ⟨hp.1,flipShot ((shot (by omega) (matchesAll false t (by omega)) (reg hp) q).mp s)⟩
  · rintro ⟨hp,s⟩
    have a := zoneHigh ht hp s
    have h : D p := ⟨hp,by simp [F,T,dx,sy] at a; omega⟩
    exact ⟨h,(shot (by omega) (matchesAll false t (by omega)) (reg h) q).mpr (flip_iff.mpr s)⟩

#print axioms eastCard
#print axioms northCard
#print axioms downCard

end Mosaic
