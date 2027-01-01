import PlusTwo
import Walls
import Holes
/-! An exact restriction-of-edges invariant, inspired by the two shifted
processes in PR 266994. Here the two regions have different shapes and
the side region also needs the finite central exclusions of Holes. -/
namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def Margin (m : Bool) (p : Point) :=
  ∃ x : ℤ, 1 ≤ x ∧ (p = L x ∨ p = Flip m (L x))

theorem splitRegion {m p} (h : Region m p) : Deep m p ∨ Margin m p ∨
    (m = false ∧ (1 ≤ p.1 ∧ p.1 ≤ 2) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 0) ∧ 2 ≤ p.1-p.2) := by
  by_cases a : 3 ≤ A p ∧ A p ≤ 4
  · right; left
    refine ⟨p.1, ?_, .inl ?_⟩ <;> cases m <;>
      simp [Region,L,A,B,Prod.ext_iff] at * <;> omega
  by_cases b : 3 ≤ A (Flip m p) ∧ A (Flip m p) ≤ 4
  · right; left
    refine ⟨(Flip m p).1, ?_, .inr ?_⟩ <;> cases m <;>
      simp [Region,L,A,B,Flip,K,J,Prod.ext_iff] at * <;> omega
  cases m <;> simp [Deep,Region,A,B,Flip,K,J] at * <;> omega

theorem transLine (m x) : T m (L x) = F (beam 0 (x+dx m)) := by
  cases m <;> simp [T,L,F,beam,dx,sy,Prod.ext_iff] <;> omega

theorem compareL {t x} (m) (ht : 2 ≤ t) (hx : 1 ≤ x) (u : Point) :
    neighbors (S t) (L x) = {u} ↔ neighbors (G 0 (tick m t)) (T m (L x)) = {T m u} := by
  have x0 : 0 ≤ x + dx m := by cases m <;> simp [dx] <;> omega
  rw [whenL ht hx,transLine,wallSingle (by omega) (tick_pos _ ht) x0 (.inr (.inl rfl)),
    tick_cast _ (by omega),show x+dx m-1=x-1+dx m by omega,← transLine,(tinj m).eq_iff]
  simp

theorem revOne {m t p u} :
    neighbors (G 0 t) (Rev m p) = {u} ↔ neighbors (G 0 t) p = {Rev m u} := by
  constructor <;> intro a <;>
    simpa only [revInv m _] using singleMove (revMap m t) (revInv m) a

theorem one {m t p} (ht : 2 ≤ t) (h : MatchAt m t) (hp : Region m p) (u : Point) :
    neighbors (S t) p = {u} ↔ neighbors (G 0 (tick m t)) (T m p) = {T m u} := by
  rcases splitRegion hp with hd|⟨x,hx,rfl|rfl⟩|⟨rfl,a,b,c⟩
  · exact deepOne h hd u
  · exact compareL m ht hx u
  · rw [(flipSym m).oneIff,compareL m ht hx,to_flip,to_flip,revOne]
  · have f := holeS t p a b
    have g : T false p ∉ vertices (G 0 (tick false t)) := by
      simpa [T,dx,sy,sub_eq_add_neg] using holeP (tick false t) p a b c
    constructor
    · intro w; exact (f ((vertex_iff _ _).mpr ⟨u,by simp [w]⟩)).elim
    · intro w; exact (g ((vertex_iff _ _).mpr ⟨T false u,by rw [w]; simp⟩)).elim

theorem arm {m t p} (ht : 2 ≤ t) (h : MatchAt m t) (hp : Region m p) (q : Point) :
    Arm (S t) p q ↔ Arm (G 0 (tick m t)) (T m p) (T m q) := by
  constructor
  · rintro ⟨u,a,d⟩
    exact ⟨_,(one ht h hp u).mp a,by simpa [Aim,T] using d⟩
  · rintro ⟨u,a,d⟩
    obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tu m) u
    exact ⟨_,(one ht h hp v).mpr a,by simpa [Aim,T] using d⟩

theorem revClear {m t p q} (h : Clear (G 0 t) p q) : Clear (G 0 t) (Rev m p) (Rev m q) := by
  rintro ⟨hd,ho⟩
  apply h
  rw [opp_mk] at ho
  have a := move (revMap m t) ho
  rw [opp_mk,mk_swap (q.1,p.2) (p.1,q.2)]
  constructor
  · cases m <;> simp [Rev,J,diag_mk] at hd ⊢ <;> tauto
  · cases m <;> simpa [Rev,J] using a

theorem safeL {m t x q} (ht : 2 ≤ t) (hx : 1 ≤ x)
    (a : Arm (S t) (L x) q) :
    Clear (S t) (L x) q ∧ Clear (G 0 (tick m t)) (T m (L x)) (T m q) := by
  obtain ⟨u,hn,d⟩ := a
  have n := (compareL m ht hx u).mp hn
  have b : Arm (G 0 (tick m t)) (T m (L x)) (T m q) := ⟨_,n,by simpa [Aim,T] using d⟩
  constructor
  · obtain ⟨rfl,rfl⟩ := (whenL ht hx _).mp hn
    exact clearL ht d
  · rw [transLine] at b ⊢
    exact wallClear (by omega) (tick_pos _ ht) (by cases m <;> simp [dx] <;> omega)
      (.inr (.inl rfl)) b

theorem sideClear {m t p q} (ht : 2 ≤ t) (hp : Margin m p) (a : Arm (S t) p q) :
    Clear (S t) p q ∧ Clear (G 0 (tick m t)) (T m p) (T m q) := by
  rcases hp with ⟨x,hx,rfl|rfl⟩
  · exact safeL ht hx a
  · have f := flipSym m
    obtain ⟨u,n,d⟩ := a
    have ne : Flip m (L x) ≠ u := by
      intro he
      subst u
      have e := (neighbor_mk (valid t).2.1 _ _).mp (show Flip m (L x) ∈ neighbors (S t) (Flip m (L x)) by simp [n])
      have b := (valid t).2.2 _ e
      simp [UnitE,mkEdge] at b
    have j : Arm (S t) (L x) (Flip m q) :=
      ⟨_,f.oneIff.mp n,by simpa only [f.twice _] using f.aim ne d⟩
    have z := safeL (m:=m) ht hx j
    constructor
    · simpa only [f.twice _] using f.clear (f.stable t) z.1
    · simpa only [to_flip,revInv m _] using revClear (m:=m) z.2

theorem shot {m t p} (ht : 2 ≤ t) (h : MatchAt m t) (hp : Region m p) (q : Point) :
    Shoot (S t) p q ↔ Shoot (G 0 (tick m t)) (T m p) (T m q) := by
  have ah := arm ht h hp q
  rcases splitRegion hp with hd|hf|⟨rfl,a,b,c⟩
  · have cc : Near p q → (Clear (S t) p q ↔ Clear (G 0 (tick m t)) (T m p) (T m q)) := by
      intro near
      obtain ⟨j,k⟩ := box hd near
      simp only [Clear,diag_mk,opp_mk,h _ _ j k,Bool.and_eq_true,bne_iff_ne]
      simp [T]
    constructor
    · intro s
      have n : mkEdge p q ∈ S (t+1) := by
        rw [nextS (by omega),step,Finset.mem_union,add_iff]; exact .inr (.inl s)
      exact ⟨ah.mp s.1,(cc (edgeNear n)).mp s.2⟩
    · intro s
      exact ⟨ah.mpr s.1,(cc (by simpa [Near,T] using nearShot (tick_pos _ ht) s)).mpr s.2⟩
  · exact ⟨fun s => ⟨ah.mp s.1,(sideClear ht hf s.1).2⟩,
      fun s => ⟨ah.mpr s.1,(sideClear ht hf (ah.mpr s.1)).1⟩⟩
  · have no : ¬ Arm (S t) p q := by
      rintro ⟨u,n,d⟩
      exact holeS t p a b ((vertex_iff _ _).mpr ⟨u,by simp [n]⟩)
    exact ⟨fun s => (no s.1).elim,fun s => (no (ah.mpr s.1)).elim⟩

theorem start (m : Bool) : MatchAt m 2 := by
  have a : ∀ e ∈ S 2, Region m e.1 → Region m e.2 →
      mkEdge (T m e.1) (T m e.2) ∈ G 0 (tick m 2) := by
    cases m <;> unfold Region <;> decide +kernel
  have b : ∀ e ∈ G 0 (tick m 2), Region m (U m e.1) → Region m (U m e.2) →
      mkEdge (U m e.1) (U m e.2) ∈ S 2 := by
    cases m <;> unfold Region <;> decide +kernel
  intro p q hp hq
  constructor
  · intro h
    have c := a _ h
    rcases mk_cases p q with e|e <;> rw [e] at c
    · exact c hp hq
    · rw [mk_swap];exact c hq hp
  · intro h
    have c := b _ h
    rcases mk_cases (T m p) (T m q) with e|e <;> rw [e] at c <;> simp only [ut] at c
    · exact c hp hq
    · rw [mk_swap];exact c hq hp

theorem matchesAll (m : Bool) (t : ℕ) (ht : 2 ≤ t) : MatchAt m t := by
  induction t,ht using Nat.le_induction with
  | base => exact start m
  | succ t ht ih =>
    intro p q hp hq
    rw [tick_succ m (by omega),nextS (by omega),nextG (tick_pos m ht)]
    simp only [step,Finset.mem_union,ih _ _ hp hq,add_iff,shots,shot ht ih hp,shot ht ih hq]

theorem transfer {m t p u} (ht : 3 ≤ t) (hp : Deep m p) :
    New t p u ↔ Fresh 0 (tick m t) (T m p) (T m u) := by
  have old : p ∈ vertices (S (t-1)) ↔ T m p ∈ vertices (G 0 (tick m (t-1))) := by
    rw [vertex_iff,vertex_iff]
    constructor
    · rintro ⟨q,hq⟩; exact ⟨_,(nbr (matchesAll m (t-1) (by omega)) hp q).mp hq⟩
    · rintro ⟨q,hq⟩
      obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tu m) q
      exact ⟨v,(nbr (matchesAll m (t-1) (by omega)) hp v).mpr hq⟩
  unfold New Fresh
  rw [old,deepOne (matchesAll m t (by omega)) hp,show tick m t - 1 = tick m (t-1) by cases m <;> simp [tick] <;> omega]
end Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
namespace Single
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
def Four (m : ℤ) (p u : Point) : Prop :=
  (p = (2*m+1,m+1) ∧ u = (2*m,m)) ∨
  (p = (2*m+1,1-m) ∧ u = (2*m,2-m)) ∨
  (p = (2*m,-m) ∧ u = (2*m-1,1-m)) ∨
  (p = (2*m-2,-m) ∧ u = (2*m-1,1-m))

def Sixteen (m : ℤ) (p u : Point) : Prop :=
  Four m p u ∨ Four m (p.2,p.1) (u.2,u.1) ∨
  Four m (1-p.1,1-p.2) (1-u.1,1-u.2) ∨
  Four m (1-p.2,1-p.1) (1-u.2,1-u.1)


theorem plusPeak {d : ℕ} (hd : 1 ≤ d) :
    Fresh 0 d (beam 0 d) (beam 0 ((d:ℤ)-1)) := by
  refine ⟨?_,ray (by omega) d hd⟩
  intro b
  obtain ⟨q,h⟩ := (vertex_iff _ _).mp b
  have v := speed ((neighbor_mk (inv _ _).2.1 _ _).mp h)
  simp only [beam] at v
  omega

theorem upper (shell : PlusShell) {k d : ℕ} {m : ℤ} (eq : d = 2^k) (hk : 3 ≤ k)
    (hm : 4 ≤ m) (de : (d:ℤ) = 2*m) (p u : Point) (east : p.2 ≤ p.1) (north : 1 ≤ p.1+p.2)
    (h : New (d+1) p u) : Four m p u := by
  have ht : 3 ≤ d+1 := by omega
  by_cases a : 5 ≤ A p
  · have g : Deep true p := by simp [Deep,A,B]; unfold A at a; omega
    have r := (transfer ht g).mp h
    rw [show tick true (d+1) = d by simp [tick]] at r
    have s := plusTips shell eq (by omega) (by omega) r
    have z : T true p = beam 0 d := by
      simp only [Deep,if_true,A,B,T,dx,sy,beam,Prod.ext_iff] at g s ⊢
      omega
    have v := r.2
    rw [z,ray (by omega) d (by omega),Finset.singleton_inj] at v
    left
    simp [T,dx,sy,beam,Prod.ext_iff] at z v ⊢
    omega
  by_cases b : 3 ≤ A p
  · have he : p = L p.1 := by
      simp [L,Prod.ext_iff]; unfold A at a b; omega
    have hn := h.2
    rw [he] at hn
    obtain ⟨w,j⟩ := (whenL (by omega) (by omega) u).mp hn
    right; left
    simp [L,Prod.ext_iff] at he j ⊢
    omega
  by_cases c : 4 ≤ p.1-p.2
  · have g : Deep false p := by simp [Deep,A,B]; unfold A at b; omega
    have r := (transfer ht g).mp h
    have s := (plusTwo shell eq hk (T false p) (T false u)
      (by simp [T,dx,sy]; unfold A at b; omega) (by simp [T,dx,sy]; omega)).mp r
    right; right
    simp [InnerTwo,T,dx,sy,Prod.ext_iff] at s ⊢
    omega
  · have z := holeS (d+1) p (by unfold A at b; omega) (by unfold A at b; omega)
    exact (z ((vertex_iff _ _).mpr ⟨u,by rw [h.2]; simp⟩)).elim

theorem lower (shell : PlusShell) {k d : ℕ} {m : ℤ} (eq : d = 2^k) (hk : 3 ≤ k)
    (hm : 4 ≤ m) (de : (d:ℤ) = 2*m) (p u : Point) (h : Four m p u) :
    New (d+1) p u := by
  have ht : 3 ≤ d+1 := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · have g : Deep true (2*m+1,m+1) := by simp [Deep,A,B]; omega
    apply (transfer ht g).mpr
    rw [show tick true (d+1) = d by simp [tick],
        show T true (2*m+1,m+1) = beam 0 d by simp [beam,T,dx,sy,Prod.ext_iff]; omega,
        show T true (2*m,m) = beam 0 ((d:ℤ)-1) by simp [beam,T,dx,sy,Prod.ext_iff]; omega]
    exact plusPeak (by omega)
  · rw [show ((2*m+1,1-m):Point) = L (d+1) by simp [L,Prod.ext_iff]; omega,
        show ((2*m,2-m):Point) = L (((d+1:ℕ):ℤ)-1) by simp [L,Prod.ext_iff]; omega]
    refine ⟨?_,line (d+1) (by omega)⟩
    intro w
    have b := (reach w).1
    simp [L] at b
  · simp only [Prod.ext_iff] at h
    have g : Deep false p := by simp [Deep,A,B]; omega
    apply (transfer ht g).mpr
    apply (plusTwo shell eq hk (T false p) (T false u)
      (by simp [T,dx,sy]; omega) (by simp [T,dx,sy]; omega)).mpr
    simp [InnerTwo,T,dx,sy]; omega

theorem classify (shell : PlusShell) {k d : ℕ} {m : ℤ} (eq : d = 2^k) (hk : 3 ≤ k)
    (hm : 4 ≤ m) (de : (d:ℤ) = 2*m) (p u : Point) :
    New (d+1) p u ↔ Sixteen m p u := by
  have hj : Sym J := by simp [Sym]
  have hc : Sym C := by simp [Sym]
  have hk' : Sym K := by simp [Sym]
  have hi := upper shell eq hk hm de
  have lo := lower shell eq hk hm de
  constructor
  · intro h
    by_cases east : p.2 ≤ p.1
    · by_cases north : 1 ≤ p.1+p.2
      · exact .inl (hi p u east north h)
      · exact .inr (.inr (.inr (hi (K p) (K u) (by simp [K]; omega) (by simp [K]; omega) (hk'.fresh h))))
    · by_cases north : 1 ≤ p.1+p.2
      · exact .inr (.inl (hi (J p) (J u) (by simp [J]; omega) (by simp [J]; omega) (hj.fresh h)))
      · exact .inr (.inr (.inl (hi (C p) (C u) (by simp [C]; omega) (by simp [C]; omega) (hc.fresh h))))
  · rintro (h|h|h|h)
    · exact lo p u h
    · exact hj.freshIff.mp (lo (J p) (J u) h)
    · exact hc.freshIff.mp (lo (C p) (C u) h)
    · exact hk'.freshIff.mp (lo (K p) (K u) h)

#print axioms classify
end Single
