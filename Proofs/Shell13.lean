import Shell12

-- Adapted from @DoyeonKim3604, PR #266994, A194435 (axial shell input).
-- https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/proofs/oeis-a194435.R1.H2.R1.H1.R1.H1.R1.H3.lean
-- Verified source SHA-256 6ec1fd5d2b4ccc3ce1f5c861a7d09f42ecca94d8427ca97cb6badac7d912038b.
-- Use local imports, isolate proof namespaces and retain only H1 in ShellGoal.
-- Reuse the identical chamber definitions and results already in Shell12.
namespace Shell12

-- Shared chamber input to both A194443 (PR #263293) and A194435.
-- The earlier A194433 proofs are credited at their source lines below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293 (via LTS Wiki)
-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
namespace Chamber1
section
namespace ToothpickGrowth.Room.Frozen.AcceptedReplay
open RoomSource.Seed RoomSource.Frontier
theorem runFits {I T} (a b : Script) (start : ℕ)
    (initial : Fits I T (run a start) (run b 0))
    (data : ∀ t, Evidence I T a b (start+t+1) (t+1) (run a (start+t)) (run b t)) :
    ∀ t, Fits I T (run a (start+t)) (run b t) := by
  intro t
  induction t with
  | zero => simpa using initial
  | succ t ih => exact step ih (data t)
end ToothpickGrowth.Room.Frozen.AcceptedReplay
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace HiddenRoofFacts
end HiddenRoofFacts
open HiddenRoofFacts
open RoomSource.Seed RoomSource.Frontier Primary
def upperRoof (H : ℕ) : Finset Edge :=
  (Finset.range (2*H)).image (fun i=>mkEdge (sideLip H true i) (sideLip H true (i+1)))
theorem roofUnion (h : ℕ) : (axial h).walls=(oneSide h 0).walls∪upperRoof h := by
  ext e
  change e∈axialRear h∪axialRoofs h ↔ e∈(axialRear h∪oneRoof h)∪upperRoof h
  simp only [axialRoofs,oneRoof,upperRoof,Finset.mem_union,Finset.mem_biUnion,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_image]
  constructor
  · rintro (b|⟨i,r,eq|eq⟩)
    · exact Or.inl (Or.inl b)
    · exact Or.inl (Or.inr ⟨i,r,eq.symm⟩)
    · exact Or.inr ⟨i,r,eq.symm⟩
  · rintro ((b|⟨i,r,eq⟩)|⟨i,r,eq⟩)
    · exact Or.inl b
    · exact Or.inr ⟨i,r,Or.inl eq.symm⟩
    · exact Or.inr ⟨i,r,Or.inr eq.symm⟩
private theorem HiddenRoofFacts.high {h : ℕ} {e : Edge} (w : e∈upperRoof h) :
    2*(h:ℤ)<e.1.1+e.1.2 ∧ 2*(h:ℤ)<e.2.1+e.2.2 := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp w
  rcases mk_cases (sideLip h true i) (sideLip h true (i+1)) with eq|eq <;> rw [eq] <;> dsimp [sideLip] <;> omega
private theorem HiddenRoofFacts.smallOffer {h t : ℕ} {c : ℤ} {e : Edge}
    (raw : e∈offers (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e.1.1+e.1.2≤c+1 ∧ e.2.1+e.2.2≤c+1 ∧
       e.1.1+e.2.2≤c ∧ e.2.1+e.1.2≤c := by
  rcases Finset.mem_union.mp raw with src|jet
  · obtain ⟨⟨p,u⟩,lit,branch⟩:=Finset.mem_biUnion.mp src
    obtain ⟨b,dir,rfl⟩:=Finset.mem_image.mp branch
    have base:=liveInsideCap lit
    have hd:=nextDirection (allTips _ _ _ _ _ lit).2 (List.mem_toFinset.mp dir)
    dsimp only at *
    rcases mk_cases p (p.1+b.1,p.2+b.2) with ord|ord <;> rw [ord] <;> dsimp
    all_goals unfold heading at hd;split at hd <;> omega
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet;split at jet
    · obtain rfl:=Finset.mem_singleton.mp jet
      rcases mk_cases (((t+1:ℕ):ℤ)-1,((t+1:ℕ):ℤ)/2-1) (((t+1:ℕ):ℤ)-1,((t+1:ℕ):ℤ)/2) with ord|ord <;> rw [ord] <;> dsimp <;> omega
    · simp at jet
theorem oneSideWithRoof (h : ℕ) (c : ℤ) (trim : c≤2*(h:ℤ)-1) (t : ℕ) :
    let a:=oneSide h c
    let b:=withCuts (axial h).walls (axialJets h) (insideCap c)
    (run b t).edges=(run a t).edges∪upperRoof h ∧ (run b t).live=(run a t).live := by
  let a:=oneSide h c;let b:=withCuts (axial h).walls (axialJets h) (insideCap c)
  have jets (n : ℕ) : b.jetsAt n=a.jetsAt n := by
    change unoriented ((axialJets h n).filter _)=oneJet h n c
    unfold axialJets oneJet; by_cases time : 4≤n ∧ n≤2*h ∧ n%2=0
    · rw [if_pos time]
      have far : ¬((n:ℤ)-1+(2*(h:ℤ)-((n:ℤ)/2-1))<c) := by omega
      by_cases near : (n:ℤ)-1+((n:ℤ)/2-1)<c
      all_goals simp [unoriented,insideCap,Finset.filter_insert,Finset.filter_singleton,near,far,time.1,time.2.1,time.2.2]
    · rw [if_neg time,if_neg (by omega)];simp [unoriented]
  change (run b t).edges=(run a t).edges∪upperRoof h ∧ (run b t).live=(run a t).live
  induction t with
  | zero=>exact ⟨roofUnion h,rfl⟩
  | succ t ih=>
    have raw : offers b (t+1) (run b t)=offers a (t+1) (run a t) := by unfold offers;rw [ih.2,jets]
    have fr : free b (t+1) (run b t)=free a (t+1) (run a t) := by
      ext e;unfold free;rw [Finset.mem_filter,Finset.mem_filter,raw,ih.1]
      by_cases offer : e∈offers a (t+1) (run a t)
      · have shape:=smallOffer offer
        have off : e∉upperRoof h := by intro atW;have hi:=high atW;omega
        have opp : oppDiag e∉upperRoof h := by
          intro atW;have hi:=high atW
          unfold oppDiag at hi
          rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with eq|eq <;> rw [eq] at hi <;> dsimp at hi <;> omega
        simp [off,opp,a,b,oneSide,withCuts]
      · simp [offer]
    have adds : accepted b (t+1) (run b t)=accepted a (t+1) (run a t) := by unfold accepted;rw [fr]
    constructor
    · change (run b t).edges∪_=((run a t).edges∪_)∪_
      rw [adds,ih.1,Finset.union_right_comm]
    · ext r;obtain ⟨p,u⟩:=r
      change (_,_)∈arrivals b (run b t).edges _ ↔ (p,u)∈arrivals a (run a t).edges _
      rw [memArrivals,memArrivals,adds,ih.1]
      have va : b.allowed p=a.allowed p := rfl
      rw [va]
      by_cases gate : a.allowed p=true
      · have keep : p.1+p.2<c := of_decide_eq_true gate
        have below : p∉vertices (upperRoof h) := by
          intro present;obtain ⟨e,atW,ep⟩:=Finset.mem_biUnion.mp present
          have hi:=high atW
          simp only [Finset.mem_insert,Finset.mem_singleton] at ep;rcases ep with rfl|rfl <;>omega
        simp [vertices,Finset.union_biUnion] at below ⊢;tauto
      · simp [gate]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal
namespace UpperHalfFacts
end UpperHalfFacts
open UpperHalfFacts
open RoomSource.Seed RoomSource.Frontier
end ToothpickGrowth.Room.Frozen.Horizontal
end
section
namespace ToothpickGrowth.Room.Frozen.AxialMidpoint
end ToothpickGrowth.Room.Frozen.AxialMidpoint
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace MidpointMasksFacts
end MidpointMasksFacts
open MidpointMasksFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Sector
open RoomSource.Seed RoomSource.Frontier Primary AxialChamber
end ToothpickGrowth.Room.Frozen.Sector
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.Horizontal.Straight
open RoomSource.Seed RoomSource.Frontier AxialChamber Primary
end ToothpickGrowth.Room.Frozen.Horizontal.Straight
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace WestCensusFacts
end WestCensusFacts
open WestCensusFacts
open RoomSource.Seed RoomSource.Frontier Primary
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem insideCropped {h t : ℕ} {c : ℤ} {p u : Point} (hp : 0<h) (trim : c≤2*(h:ℤ)-1)
    (live : (p,u)∈(run (oneSide h c) t).live) : sideInside (2*h) p := by
  have eq:=(oneSideWithRoof h c trim t).2
  have r : (p,u)∈(run (withCuts (axial h).walls (axialJets h) (insideCap c)) t).live := eq.symm ▸ live
  exact (Oblique.capturedAxial h hp (insideCap c) t p u r).1
theorem allAgeRear {h t : ℕ} {c : ℤ} {p u : Point} (hp : 0<h) (trim : c≤2*(h:ℤ)-1)
    (live : (p,u)∈(run (oneSide h c) t).live) : Terminal h p u ∨ 1<p.1 := by
  by_cases east : 1<p.1
  · exact Or.inr east
  left
  have cell:=insideCropped hp trim live
  have at1 : p.1=1 ∧ 0<p.2 ∧ p.2<2*h ∧ p.2%2=1 := by dsimp [sideInside] at cell;omega
  have ux : u.1=2 := by
    cases t with
    | zero=>simp [run,initial,oneSide] at live
    | succ t=>
      have lag : p.1+p.2<level (t+1) := by
        have lim:=(allTips _ _ _ _ _ live).1.2.1;unfold level;omega
      obtain ⟨v,source,_,_,near⟩:=parentOfDelayed live lag
      have prev:=insideCropped hp trim source
      have hd:=(allTips _ _ _ _ _ live).2
      dsimp [sideInside,Adjacent] at prev near
      unfold heading at hd;split at hd <;> omega
  let i:=((p.2-1)/2).toNat
  have ii : (i:ℤ)=(p.2-1)/2 := Int.toNat_of_nonneg (by omega)
  exact ⟨i,by omega,Prod.ext at1.1 (by dsimp;omega),ux⟩
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
namespace NorthLateFacts
end NorthLateFacts
open NorthLateFacts
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
private theorem NorthLateFacts.mkTouches {a b p : Point} (v : touches (mkEdge a b) p) : a=p ∨ b=p := by
  rcases mk_cases a b with t|t <;> rw [t] at v <;> dsimp [touches] at v <;> tauto
theorem northNoWallCrossLate (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (limit : c≤2*(h:ℤ)-1)
    (watch : northWatched s c e)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) (dia : isDiag e=true) :
    oppDiag e∉((northFrame s).script (northChild s c)).walls := by
  intro hit
  obtain ⟨f,hf,img⟩:=Finset.mem_image.mp hit
  have dg : isDiag f=true := by
    rw [←(northFrame s).edge_diag f,img]; exact opposite_is_diagonal dia
  obtain ⟨a,b,loc,se⟩:=Oblique.axialWallShape hf dg
  rw [←loc,Frame.edge_mk,northAt,northAt] at img
  let P:=northPlace s a
  let Q:=northPlace s b
  have oriented : P.2<Q.2 := by dsimp [P,Q,northPlace]; unfold sideDiagonal at se; omega
  have corners : mkEdge (e.1.1,e.2.2) (e.2.1,e.1.2)=oppDiag e := rfl
  have near : Adjacent e.1 e.2 := by
    have u:=(currentEdges (allTips h c t) add).2.2
    unfold heading at u; unfold Adjacent; split at u <;> omega
  have box:=northWatchRange near (show northWatched s c (mkEdge e.1 e.2) from watch.1.symm ▸ watch)
  have h1 : e.1.2≤2*(h:ℤ)-1 := by omega
  have h2 : e.2.2≤2*(h:ℤ)-1 := by omega
  have whereAt : 1<P.1 ∧ P.1+P.2<c ∧ Q.2≤2*(h:ℤ)-1 := by
    rcases in_mk_edge (img.trans corners.symm) with ⟨u,v⟩|⟨u,v⟩
    all_goals change P=_ at u; change Q=_ at v; rw [u,v] at oriented ⊢; dsimp at oriented ⊢; omega
  obtain ⟨n,_,wall⟩:=northDiagonalBorn s base age se whereAt.1 whereAt.2.1 whereAt.2.2
  rw [img] at wall
  have good : mkEdge e.1 e.2∈accepted (oneSide h c) (t+1) (run (oneSide h c) t) := by rwa [watch.1]
  exact Oblique.noFuture (k:=n) good (by rwa [watch.1]) (by rwa [watch.1])
private theorem NorthLateFacts.toPlacedJet {s : Seed} {c : ℤ} {t : ℕ} {p q : Point}
    (sched : (p,q)∈axialJets s.H t) (right : 1<(northPlace s p).1)
    (cap : (northPlace s p).1+(northPlace s p).2<c) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt t := by
  have image0 : mkEdge p q∈(northChild s c).jetsAt t :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨sched,decide_eq_true ⟨right,cap⟩⟩,rfl⟩
  change _∈((northChild s c).jetsAt t).image (northFrame s).edge
  simpa only [Frame.edge_mk,northAt] using Finset.mem_image_of_mem (northFrame s).edge image0
private theorem NorthLateFacts.turnEntry (s : Seed) {h t : ℕ} {c : ℤ} {p q u : Point}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : c≤2*(h:ℤ)-1)
    (w : northWatched s c (mkEdge (northPlace s p) (northPlace s q)))
    (hit : mkEdge (northPlace s p) (northPlace s q)∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (live : (northPlace s p,u)∈(run (oneSide h c) t).live)
    (turn : northPlace s q-northPlace s p∈branchDirs ((northPlace s p).1-u.1,(northPlace s p).2-u.2)) :
    mkEdge (northPlace s p) (northPlace s q)∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) (mkEdge (northPlace s p) (northPlace s q)) := by
  have hd:=nextDirection (allTips _ _ _ _ _ live).2 turn
  have close : Adjacent (northPlace s p) (northPlace s q) := by
    change heading (t+1) ((northPlace s q).1-(northPlace s p).1) ((northPlace s q).2-(northPlace s p).2) at hd
    unfold heading at hd; unfold Adjacent; split at hd <;> omega
  have lnear : Adjacent p q := by dsimp [Adjacent,northPlace] at close ⊢; omega
  obtain ⟨right,rightQ,pc,qc⟩:=northWatchRange close w
  have cap:=liveInsideCap live
  have ps : (northPlace s p).2≤2*(h:ℤ)-2 := by omega
  by_cases inn : sideInside (2*s.H) p
  · right
    refine ⟨northPlace s p,u,insideAt.mpr ⟨inn,right,cap⟩,live,?_⟩
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by
      change mkEdge _ (northPlace s p+(northPlace s q-northPlace s p))=_
      congr 1; abel⟩
  · have inner := (northWatchInside lnear w).resolve_left inn
    have qw : (northPlace s q).2≤2*(h:ℤ)-1 := by omega
    have rim:=(northEntryClosed s base age inner lnear right rightQ pc qc (by omega) qw hit).resolve_left inn
    exact Or.inl (toPlacedJet (northOnlyScripted s base age big rim inner right cap (by omega) live turn) right cap)
theorem northEnterLate (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge}
    (base : 5<c) (age : 3 ≤ s.r) (big : 2 ≤ s.H) (stop : c≤2*(h:ℤ)-1)
    (w : northWatched s c e)
    (hit : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t)) :
    e∈((northFrame s).script (northChild s c)).jetsAt (t+1-(2*s.r-2)) ∨
    fromInside (northInterior s c) (run (oneSide h c) t) e := by
  have raw:=(Finset.mem_filter.mp (Finset.mem_filter.mp hit).1).1
  let g:=northFrame s
  rcases Finset.mem_union.mp raw with branches|jet
  · obtain ⟨⟨a,u⟩,live,br⟩:=Finset.mem_biUnion.mp branches
    obtain ⟨d,turn,eq⟩:=Finset.mem_image.mp br
    change mkEdge a (a+d)=e at eq
    let p:=g.inverse a
    let q:=g.inverse (a+d)
    have pa : northPlace s p=a := g.point_inverse _
    have qb : northPlace s q=a+d := g.point_inverse _
    change mkEdge a (a+d)=e at eq
    have er : mkEdge (northPlace s p) (northPlace s q)=e := by rwa [pa,qb]
    rw [←er] at w hit ⊢
    apply turnEntry s base age big stop w hit (by rwa [pa])
    rw [pa,qb,show a+d-a=d by abel];exact List.mem_toFinset.mp turn
  · change e∈oneJet h (t+1) c at jet
    let p:=g.inverse e.1
    let q:=g.inverse e.2
    have pa : northPlace s p=e.1 := g.point_inverse _
    have qb : northPlace s q=e.2 := g.point_inverse _
    have eq : mkEdge (northPlace s p) (northPlace s q)=e := by rw [pa,qb,w.1]
    have near : Adjacent p q := by
      have hd:=(currentEdges (allTips h c t) hit).2.2
      rw [←pa,←qb] at hd
      dsimp [heading,Adjacent,northPlace] at hd ⊢; split at hd <;> omega
    have ins:=northWatchInside near (eq.symm ▸ w)
    have both:=bothVertices (eq.symm ▸ jet)
    rcases ins with ip|iq
    · exact False.elim (northJetMiss s age ip both.1)
    · exact False.elim (northJetMiss s age iq both.2)
theorem northParentWatchLate {s : Seed} {h t : ℕ} {c : ℤ} {e : Edge} {p : Point}
    (size : 0<h) (stop : c≤2*(h:ℤ)-1)
    (inside : northInterior s c p) (new : p∉vertices (run (oneSide h c) t).edges)
    (add : e∈accepted (oneSide h c) (t+1) (run (oneSide h c) t))
    (whereAt : touches e p) : northWatched s c e := by
  have make (a b : Point) (repr : mkEdge a b=e) (src : admittedNorth c a) (target : b=p) :
      northWatched s c e := by
    apply watchArrival inside whereAt (repr ▸ canon_mk _ _) (northOffWall inside whereAt)
    have dst : admittedNorth c b := target ▸ inside.2
    rw [←repr];rcases mk_cases a b with v|v <;> rw [v]
    · exact ⟨src,dst⟩
    · exact ⟨dst,src⟩
  have touch (a b : Point) (repr : mkEdge a b=e) (old : a∈vertices (run (oneSide h c) t).edges) : b=p := by
    rcases mkTouches (repr.symm ▸ whereAt) with rfl|hit
    · exact False.elim (new old)
    · exact hit
  rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_filter.mp add).1).1 with branch|jet
  · obtain ⟨⟨a,u⟩,live,choice⟩:=Finset.mem_biUnion.mp branch
    obtain ⟨b,dir,repr⟩:=Finset.mem_image.mp choice
    change mkEdge a (a+b)=e at repr
    have target:=touch a (a+b) repr (liveOld rfl live)
    have next : 1<a.1+b.1 := by have x:=inside.2.1; rw [←target] at x; exact x
    have status:=allAgeRear size stop live
    apply make a (a+b) repr ⟨?_,liveInsideCap live⟩ target
    rcases status with ⟨i,_,pos,fromR⟩|west
    · obtain ⟨bx,by'⟩:=b
      rw [pos] at dir next
      have d:=List.mem_toFinset.mp dir
      change (bx,by')∈branchDirs (1-u.1,2*(i:ℤ)+1-u.2) at d
      rw [show 1-u.1= -1 by omega] at d
      by_cases yy : 2*(i:ℤ)+1-u.2=0 <;> simp [branchDirs,yy] at d <;> dsimp at next <;> omega
    · exact west
  · change e∈oneJet h (t+1) c at jet
    unfold oneJet at jet; split at jet
    · rename_i test
      have eq:=(Finset.mem_singleton.mp jet).symm
      have orig:=jetSource (c:=c) test.1 test.2.1
      obtain ⟨f,wall,inc⟩:=Finset.mem_biUnion.mp orig
      have old : ((↑(t+1:ℕ):ℤ)-1,(↑(t+1:ℕ):ℤ)/2-1)∈vertices (run (oneSide h c) t).edges := Finset.mem_biUnion.mpr ⟨f,wallsRemain (oneSide h c) t wall,inc⟩
      apply make _ _ eq ⟨by dsimp; omega,test.2.2.2⟩ (touch _ _ eq old)
    · simp at jet
theorem northInputTime (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (cut : c≤2*(h:ℤ)-1)
    (input : e∈((northFrame s).script (northChild s c)).jetsAt (t+1)) : 2*s.r-2+t≤2*h := by
  obtain ⟨f,hf,_⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,both,_⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
  have withinRegion : 1<(northPlace s p).1 ∧ (northPlace s p).1+(northPlace s p).2<c := of_decide_eq_true mask
  change (p,q)∈axialJets s.H (t+1) at jet
  unfold axialJets at jet;split at jet
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [northPlace] at withinRegion <;> omega
  · simp at jet
theorem northForever (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (cut : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) :
    Fits (northInterior s c) (northWatched s c)
      (run (oneSide h c) (2*s.r-2+t)) (run ((northFrame s).script (northChild s c)) t) := by
  apply runFits _ _ (2*s.r-2) (northInitial s h c age) _ t
  intro q
  constructor
  · intro p inside
    change insideCap c p=northMask s c ((northFrame s).inverse p)
    have pt : northPlace s ((northFrame s).inverse p)=p := (northFrame s).point_inverse p
    simp [insideCap,northMask,pt,inside.2.1]
  · intro e _; rfl
  · exact fun watch dg=>watchShadow watch dg
  · exact wallsRemain _ _
  · intro e w a dg;exact northNoWallCrossLate s base age cut w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact northEmit s base age (northInputTime s cut jet) jet
  · intro e w hit
    have d:=northEnterLate s base age big cut w hit
    rwa [show 2*s.r-2+q+1-(2*s.r-2)=q+1 by omega] at d
  · exact fun _ raw=>northLocalize raw
  · exact fun i empty a inc=>northParentWatchLate (by omega) cut i empty a inc
  · exact fun i empty a inc=>northLocalWatch i empty a inc
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary AcceptedReplay
theorem slantInputTime (s : Seed) {h t : ℕ} {c : ℤ} {e : Edge} (range : c≤3*(h:ℤ))
    (input : e∈((slantFrame s).script (slantChild s c)).jetsAt (t+1)) :
    2*(s.r+1)+t≤2*h := by
  obtain ⟨f,hf,_⟩:=Finset.mem_image.mp input
  obtain ⟨⟨p,q⟩,both,_⟩:=Finset.mem_image.mp hf
  obtain ⟨jet,mask⟩:=Finset.mem_filter.mp both
  have cap : (slantPlace s p).1+(slantPlace s p).2<c := of_decide_eq_true mask
  change (p,q)∈obJets s.H (t+1) at jet
  unfold obJets at jet;split at jet
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Nat.add_sub_cancel] at jet
    rcases jet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp [slantPlace,obLip,Seed.r,Prod.swap] at cap ⊢ <;> omega
  · simp at jet
theorem slantForever (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ)) (big : 2 ≤ s.H) (t : ℕ) :
    Fits (slantInterior s c) (slantWatched s c)
      (run (oneSide h c) (2*(s.r+1)+t)) (run ((slantFrame s).script (slantChild s c)) t) := by
  apply runFits _ _ (2*(s.r+1)) (slantInitial s h c big) _ t
  intro q
  constructor
  · intro p _
    change insideCap c p=slantMask s c ((slantFrame s).inverse p)
    unfold slantMask;rw [show slantPlace s ((slantFrame s).inverse p)=p from (slantFrame s).point_inverse p]
  · intro e _;rfl
  · exact fun w dg=>watchShadow w dg
  · exact wallsRemain _ _
  · intro e w a dg;exact slantNoWallCross s range w a dg
  · intro e _ free;rwa [accepted_eq_free]
  · intro e _ jet;exact slantEmit s (slantInputTime s range jet) jet
  · intro e w hit;exact slantEnter s range big w hit
  · exact fun _ raw=>slantLocalize raw
  · exact fun i absent a inc=>slantParentWatch big i absent a inc
  · exact fun i absent a inc=>slantLocalWatch big i absent a inc
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem boundedAddresses {h k : ℕ} {c : ℤ} (base : 5<c)
    (cut : c≤2*(h:ℤ)-1) (extent : h<2^k) (t : ℕ) (p u : Point)
    (live : (p,u)∈(run (oneSide h c) t).live) : GasketCensus h k t p u := by
  induction t generalizing p u with
  | zero=>simp [run,initial,oneSide] at live
  | succ t ih=>
    by_cases early : t+1≤2*h
    · exact twoGasketCensus h k c base (by omega) _ (by omega) early p u live
    have late : 2*h≤t := by omega
    rcases allAgeRear (by omega) cut live with term|inner
    · exact Or.inl term
    right
    have cap:=liveInsideCap live
    have lag : p.1+p.2<level (t+1) := by unfold level;omega
    have buried : p.2<((t+1:ℕ):ℤ)-2 := by omega
    obtain ⟨v,parent,br,edge,adj⟩:=parentOfDelayed live lag
    have ap:=liveInsideCap parent
    rcases ih u v parent with terminal|⟨east,_,top|slant|northOld|slantOld⟩
    · obtain ⟨i,_,eq,fromR⟩:=terminal
      have xx : u.1=1 := congrArg Prod.fst eq
      have dir:=br; change (p.1-u.1,p.2-u.2)∈branchDirs (u.1-v.1,u.2-v.2) at dir
      rw [show u.1-v.1= -1 by omega] at dir
      by_cases y : u.2-v.2=0 <;> simp [branchDirs,y] at dir <;> omega
    · omega
    · dsimp [level] at slant;omega
    · obtain ⟨s,age,big,done,w,inw,wp⟩:=northOld
      let q:Point:=(p.2-(2*(s.r:ℤ)-4),p.1-(1+s.y))
      have pq : northPlace s q=p := by apply Prod.ext <;> dsimp [q,northPlace] <;> omega
      have ad : Adjacent q w := by
        rw [←wp,←pq] at adj; dsimp [Adjacent,northPlace] at adj ⊢; omega
      have g:=northKeepsDelayed (h:=h) (t:=t) (u:=u) s base age big inw ad (wp ▸ east) (pq ▸ inner)
          (wp ▸ ap) (pq ▸ cap) (by rw [wp]; omega) (by rw [pq]; omega)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      refine ⟨inner,?_,Or.inr (Or.inr (Or.inl ⟨s,age,big,done,q,g,pq⟩))⟩
      rw [←pq];dsimp [sideInside,northPlace] at g ⊢;omega
    · obtain ⟨s,big,done,w,inw,wp⟩:=slantOld
      let q : Point := (p.1-(2*(s.U:ℤ)+s.V+s.H+2),p.2-((s.U:ℤ)+2*s.V+s.H))
      have pq : slantPlace s q=p := by apply Prod.ext <;> dsimp [q,slantPlace] <;> omega
      have ad : Adjacent q w := by
        rw [←wp,←pq] at adj; dsimp [Adjacent,slantPlace] at adj ⊢; omega
      have g:=slantKeepsDelayed (h:=h) (t:=t) (u:=u) s (by omega) inw ad (wp ▸ ap) (pq ▸ cap)
          (by rwa [wp,pq]) (by rwa [pq]) (by rwa [pq])
      refine ⟨inner,?_,Or.inr (Or.inr (Or.inr ⟨s,big,done,q,g,pq⟩))⟩
      rw [←pq];dsimp [obInside,slantPlace] at g ⊢;omega
theorem northEverTip (s : Seed) {h : ℕ} {c : ℤ} (base : 5<c) (proper : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) (t : ℕ) (p u : Point)
    (inside : sideInside (2*s.H) p) (mask : northMask s c p=true) :
    ((northPlace s p,northPlace s u)∈(run (oneSide h c) (2*s.r-2+t)).live) ↔
    (p,u)∈(run (northChild s c) t).live :=
  ((northForever s base proper age big t).tips
    (insideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (northPlacedTips s c t p u)
theorem northEverWitness (s : Seed) {h T : ℕ} {c : ℤ} (base : 5<c) (proper : c≤2*(h:ℤ)-1)
    (age : 3 ≤ s.r) (big : 2 ≤ s.H) {p U : Point}
    (inside : sideInside (2*s.H) p) (right : 1<(northPlace s p).1)
    (live : (northPlace s p,U)∈(run (oneSide h c) T).live) :
    2*s.r-2<T ∧ ∃u,northPlace s u=U ∧ (p,u)∈(run (northChild s c) (T-(2*s.r-2))).live := by
  have cut:=liveInsideCap live
  have w:=(allTips h c T _ _ live).1.2.1
  have low:=(northInteriorBounds (insideAt.mpr ⟨inside,right,cut⟩)).2
  have past : 2*s.r-2<T := by omega
  let u:=(northFrame s).inverse U
  have place : northPlace s u=U := (northFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (northEverTip s base proper age big _ p u inside (decide_eq_true ⟨right,cut⟩)).mp
  rwa [place,show 2*s.r-2+(T-(2*s.r-2))=T by omega]
theorem slantEverTip (s : Seed) {h : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) (t : ℕ) (p u : Point)
    (inside : obInside s.H p) (mask : slantMask s c p=true) :
    ((slantPlace s p,slantPlace s u)∈(run (oneSide h c) (2*(s.r+1)+t)).live) ↔
    (p,u)∈(run (slantChild s c) t).live :=
  ((slantForever s range big t).tips
    (slantInsideAt.mpr ⟨inside,of_decide_eq_true mask⟩)).trans (slantPlacedTips s c t p u)
theorem slantEverWitness (s : Seed) {h T : ℕ} {c : ℤ} (range : c≤3*(h:ℤ))
    (big : 2 ≤ s.H) {p U : Point} (inside : obInside s.H p)
    (live : (slantPlace s p,U)∈(run (oneSide h c) T).live) :
    2*(s.r+1)<T ∧ ∃u,slantPlace s u=U ∧ (p,u)∈(run (slantChild s c) (T-2*(s.r+1))).live := by
  have cut:=liveInsideCap live
  have bound:=(allTips h c T _ _ live).1.2.2
  have past : 2*(s.r+1)<T := by dsimp [slantPlace,obInside,Seed.r] at bound inside ⊢;omega
  let u:=(slantFrame s).inverse U
  have place : slantPlace s u=U := (slantFrame s).point_inverse _
  refine ⟨past,u,place,?_⟩
  apply (slantEverTip s range big _ p u inside (decide_eq_true cut)).mp
  rwa [place,show 2*(s.r+1)+(T-2*(s.r+1))=T by omega]
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Frozen.AxialChamber
open RoomSource.Seed RoomSource.Frontier Primary
theorem lateOfChildren {h k T : ℕ} {c : ℤ} (base : 5<c)
    (cut : c≤2*(h:ℤ)-1) (extent : h<2^k) (time : c+2≤(T:ℤ))
    (north : ∀ n, T-1≤n → n≤T → ∀s : Seed, 3 ≤ s.r → 2 ≤ s.H → s.r+s.H≤2^k → 2*s.r-2<n →
      (run (northChild s c) (n-(2*s.r-2))).live=∅)
    (slant : ∀ n, T-1≤n → n≤T → ∀s : Seed, 2 ≤ s.H → s.r+s.H≤2^k → 2*(s.r+1)<n →
      (run (slantChild s c) (n-2*(s.r+1))).live=∅) :
    (run (oneSide h c) T).live=∅ := by
  have noEast {n : ℕ} (near : T-1≤n) (last : n≤T) {p u : Point}
      (right : 1<p.1) (live : (p,u)∈(run (oneSide h c) n).live) : False := by
    have cap:=liveInsideCap live
    rcases boundedAddresses base cut extent n p u live with ⟨i,_,rfl,_⟩|⟨_,_,top|face|nr|sr⟩
    · norm_num at right
    · omega
    · dsimp [level] at face;omega
    · obtain ⟨s,age,big,fin,v,inn,rfl⟩:=nr
      obtain ⟨before,u,_,record⟩:=northEverWitness s base cut age big inn right live
      rw [north n near last s age big fin before] at record;exact Finset.notMem_empty _ record
    · obtain ⟨s,big,fin,v,inn,rfl⟩:=sr
      obtain ⟨before,u,_,record⟩:=slantEverWitness s (by omega) big inn live
      rw [slant n near last s big fin before] at record;exact Finset.notMem_empty _ record
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p,u⟩ hot
  rcases allAgeRear (by omega) cut hot with term|right
  · obtain ⟨i,_,pos,fromR⟩:=term
    have cap:=liveInsideCap hot
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show T≠0 by omega)
    have lag : p.1+p.2<level (n+1) := by unfold level;omega
    obtain ⟨v,old,_⟩:=parentOfDelayed hot lag
    exact noEast (by omega) (by omega) (by omega) old
  · exact noEast (by omega) (by omega) right hot
end ToothpickGrowth.Room.Frozen.AxialChamber
end
section
namespace ToothpickGrowth.Room.Primary
theorem cellBitAddress (i j : ℕ) : cell i j ≠ 0 ↔ i &&& j = 0 := by
  generalize hs : i+j = n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases origin : n=0
    · obtain rfl : i=0 := by omega
      obtain rfl : j=0 := by omega
      change (1 : ZMod 2) ≠ 0 ↔ 0=0
      decide
    cases i using Nat.bitCasesOn with
    | bit a i =>
      cases j using Nat.bitCasesOn with
      | bit b j =>
        have smaller : i+j<n := by
          rw [Nat.bit_val,Nat.bit_val] at hs
          omega
        have lower := ih (i+j) smaller i j rfl
        rw [Nat.land_bit]
        cases a <;> cases b <;>
          simp [Nat.bit_val,evenEven,oddEven,evenOdd,oddOdd,lower]
end ToothpickGrowth.Room.Primary
end
end Chamber1


open RoomSource.Seed
open Chamber1.ToothpickGrowth.Room
open Chamber1.ToothpickGrowth.Room.Frozen
open Chamber1.ToothpickGrowth.Room.Frozen.ChamberSnapshots
open Chamber1.ToothpickGrowth.Room.Frozen.AxialChamber

open Chamber1.ToothpickGrowth.Room.Primary

set_option maxHeartbeats 4000000 in
theorem solvedH3 : OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1.H3 := by
  let K (c:ℤ) (p:RoomSource.Seed.Point) := decide (p.1+p.2<c)
  let read (o : Bool) (h : ℕ) (p : RoomSource.Seed.Point → Bool) (t : ℕ) :=
    (compactState o h p t).2
  have bridge : read = masked := by
    funext o h p t
    exact congrArg Prod.snd (compactStateEq o h p t)
  change (∀k T:ℕ,∀c,let d:ℕ:=2^k
    8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
    (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
     2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→ read false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))=∅)∧
     (2*r+2<n→ read true h (K (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))=∅))→ read false d (K c) T=∅)
  rw [bridge]
  intro k T c
  dsimp only
  intro span base cut time subset
  let d:ℕ:=2^k
  have daughters (n : ℕ) (low : T-1≤n) (high : n≤T) :=
    subset n (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  change 8≤d at span
  change c<2*(d:ℤ) at cut
  have cap : c≤2*(d:ℤ)-1 := by omega
  have next : 2^(k+1)=2*d := pow_succ' ..
  change masked false d (insideCap c) T=∅
  rw [maskedAx,(oneSideWithRoof d c cap T).2]
  have placed (s : Seed) (n : ℕ) (near : T-1≤n) (last : n≤T)
      (big : 2≤ s.H) (fits : s.r+s.H≤2^(k+1)) :
      (3≤ s.r → 2*s.r-2<n → masked false s.H (fun p=>decide
        ((s.V:ℤ)+s.H< s.U+p.2 ∧ p.1+p.2<c-3*s.U-s.V-s.H+3)) (n-(2*s.r-2))=∅) ∧
      (2*s.r+2<n → masked true s.H (fun p=>decide
        (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2)) (n-(2*s.r+2))=∅) := by
    have observe := daughters n near last s.h s.u s.v ((cellBitAddress s.u s.v).mp s.alive)
    have ux : 2*2^s.h*s.u=s.U := by unfold Seed.U; rw [pow_succ']; ac_rfl
    have vy : 2*2^s.h*s.v=s.V := by unfold Seed.V; rw [pow_succ']; ac_rfl
    rw [ux,vy] at observe
    exact observe big (by simpa only [next,d,Seed.r,Seed.H] using fits)
  apply lateOfChildren (k:=k+1) base cap (by rw [next]; omega) time
  · intro n near last s age big fits started
    have pair := (placed s n near last big fits).1 age started
    have north : (fun p : Point=>decide ((s.V:ℤ)+s.H< s.U+p.2 ∧
        p.1+p.2<c-3*s.U-s.V-s.H+3))=northMask s c := by
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [northMask,northPlace,Seed.y,Seed.r,Nat.cast_add,decide_eq_true_eq]
      omega
    change masked false s.H _ (n-(2*s.r-2))=∅ at pair
    rw [north,maskedAx] at pair
    exact pair
  · intro n near last s big fits started
    obtain ⟨_,q⟩ := placed s n near last big fits
    have clock : 2*(s.r+1)=2*s.r+2 := by omega
    have quiet := q (by omega)
    have slant : (fun p : Point=>decide (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2))=slantMask s c := by
      funext p
      apply Bool.eq_iff_iff.mpr
      change decide (p.1+p.2<c-3*(s.U:ℤ)-3*s.V-2*s.H-2)=true ↔
        decide ((2*(s.U:ℤ)+s.V+s.H+2+p.1)+((s.U:ℤ)+2*s.V+s.H+p.2)<c)=true
      simp only [decide_eq_true_eq]
      omega
    change masked true s.H _ (n-(2*s.r+2))=∅ at quiet
    rw [slant,maskedOb,←clock] at quiet
    exact quiet
end Shell12

theorem Shell13.solved : OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1.H3 :=
  Shell12.solvedH3
