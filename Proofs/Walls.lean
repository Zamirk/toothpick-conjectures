import Single
namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

def C (p : Point) : Point := (1-p.1,1-p.2)
def K (p : Point) : Point := (1-p.2,1-p.1)
def Sym (f : Point → Point) := f = id ∨ f = J ∨ f = C ∨ f = K

theorem Sym.twice {f} (hf : Sym f) : Function.Involutive f := by
  intro p
  rcases hf with rfl|rfl|rfl|rfl <;> simp [J,C,K]

theorem Sym.aim {f} (hf : Sym f) {p u q : Point} (ne : p ≠ u) (h : Aim p u q) : Aim (f p) (f u) (f q) := by
  have diff : p.1 ≠ u.1 ∨ p.2 ≠ u.2 := by simp [Prod.ext_iff] at ne; tauto
  rcases hf with rfl|rfl|rfl|rfl <;>
    simp only [Aim,J,C,K,id_eq,branchDirs] at h ⊢ <;>
    split_ifs at h <;> split_ifs <;>
    (try simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢) <;>
    first | omega | grind

def Stable (f : Point → Point) (t : ℕ) :=
  ∀ p q, mkEdge p q ∈ S t → mkEdge (f p) (f q) ∈ S t

theorem Sym.one {f t} (hf : Sym f) (h : Stable f t) {p u}
    (hu : neighbors (S t) p = {u}) : neighbors (S t) (f p) = {f u} := by
  ext q
  rw [neighbor_mk (valid t).2.1,Finset.mem_singleton]
  have e := neighbor_mk (valid t).2.1 p (f q)
  rw [hu,Finset.mem_singleton] at e
  constructor
  · intro hm
    have m := h _ _ hm
    rw [hf.twice] at m
    rw [← e.mpr m,hf.twice]
  · rintro rfl
    have m := h _ _ (e.mp (hf.twice _))
    simpa only [hf.twice _] using m

theorem Sym.clear {f t} (hf : Sym f) (h : Stable f t) {p q}
    (c : Clear (S t) p q) : Clear (S t) (f p) (f q) := by
  rintro ⟨hd,ho⟩
  apply c
  rw [opp_mk] at ho
  have b := h _ _ ho
  rw [opp_mk]
  constructor
  · rcases hf with rfl|rfl|rfl|rfl <;> simp only [diag_mk,Bool.and_eq_true,bne_iff_ne,J,C,K,id_eq] at hd ⊢ <;> omega
  · rcases hf with rfl|rfl|rfl|rfl <;> simp [J,C,K] at b <;> first | exact b | rw [mk_swap]; exact b

theorem Sym.shot {f t} (hf : Sym f) (h : Stable f t) {p q}
    (a : Shoot (S t) p q) : Shoot (S t) (f p) (f q) := by
  obtain ⟨⟨u,n,d⟩,c⟩ := a
  have ne : p ≠ u := by
    intro he
    subst u
    have e := (neighbor_mk (valid t).2.1 p p).mp (by simp [n])
    have b := (valid t).2.2 _ e
    simp [UnitE,mkEdge] at b
  exact ⟨⟨_,hf.one h n,hf.aim ne d⟩,hf.clear h c⟩

theorem Sym.stable {f} (hf : Sym f) (t : ℕ) : Stable f t := by
  induction t with
  | zero => intro p q h; simp [S] at h
  | succ t ih =>
    intro p q h
    cases t with
    | zero =>
      simp only [S,Finset.mem_singleton] at h ⊢
      rcases in_mk_edge h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases hf with rfl|rfl|rfl|rfl <;> decide
    | succ t =>
      rw [nextS (by omega), step,Finset.mem_union,add_iff] at h ⊢
      rcases h with a|a|a
      · exact .inl (ih _ _ a)
      · exact .inr (.inl (hf.shot ih a))
      · exact .inr (.inr (hf.shot ih a))

def New (t : ℕ) (p u : Point) := p ∉ vertices (S (t-1)) ∧ neighbors (S t) p = {u}

theorem Sym.fresh {f} (hf : Sym f) {t p u} (a : New t p u) : New t (f p) (f u) := by
  refine ⟨?_,hf.one (hf.stable t) a.2⟩
  intro bad
  obtain ⟨q,hq⟩ := (vertex_iff _ _).mp bad
  have m := hf.stable _ _ _ ((neighbor_mk (valid _).2.1 _ _).mp hq)
  rw [hf.twice] at m
  exact a.1 ((vertex_iff _ _).mpr ⟨_,(neighbor_mk (valid _).2.1 _ _).mpr m⟩)

theorem Sym.oneIff {f} (hf : Sym f) {t p u} :
    neighbors (S t) (f p) = {u} ↔ neighbors (S t) p = {f u} := by
  constructor <;> intro a <;> simpa only [hf.twice _] using hf.one (hf.stable _) a

theorem Sym.freshIff {f} (hf : Sym f) {t p u} : New t (f p) (f u) ↔ New t p u := by
  exact ⟨fun h => by simpa only [hf.twice _] using hf.fresh h,hf.fresh⟩
end Single
namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def L (x : ℤ) : Point := (x,1-(x-1)/2)

theorem parent {t : ℕ} (ht : 1 ≤ t) {p q : Point} (fresh : p ∉ vertices (S t))
    (h : q ∈ neighbors (S (t+1)) p) :
    q ∈ vertices (S t) ∧ Near p q ∧ (t%2 = 1 → p.1 = q.1 ∨ p.2 = q.2) := by
  have e := (neighbor_mk (valid _).2.1 _ _).mp h
  refine ⟨?_,edgeNear e,?_⟩
  · rw [nextS ht,step,Finset.mem_union,add_iff] at e
    rcases e with e|e|e
    · exact (fresh ((vertex_iff _ _).mpr ⟨_,(neighbor_mk (valid _).2.1 _ _).mpr e⟩)).elim
    · obtain ⟨u,n,_⟩ := e.1
      exact (fresh ((vertex_iff _ _).mpr ⟨u,by simp [n]⟩)).elim
    · obtain ⟨u,n,_⟩ := e.1
      exact (vertex_iff _ _).mpr ⟨u,by simp [n]⟩
  · intro odd
    obtain ⟨c,prof⟩ := (profile t).2
    have d := (prof p fresh q h).1
    simp [diag_mk,odd] at d
    grind

theorem reach {t : ℕ} {p : Point} (hp : p ∈ vertices (S t)) :
    p.1 ≤ t ∧ p.1 - p.2 ≤ (t:ℤ)-1+((t:ℤ)-1)/2 := by
  induction t generalizing p with
  | zero => simp [S,vertices] at hp
  | succ t ih =>
    by_cases h : p ∈ vertices (S t)
    · have := ih h
      omega
    by_cases ht : 1 ≤ t
    · obtain ⟨q,hq⟩ := (vertex_iff _ _).mp hp
      obtain ⟨b,n,u⟩ := parent ht h hq
      have := ih b
      unfold Near at n
      omega
    · obtain rfl : t = 0 := by omega
      simp [S,vertices,mkEdge,ptLe] at hp
      rcases hp with rfl|rfl <;> decide

theorem speedS {t : ℕ} {p q : Point} (h : mkEdge p q ∈ S t) : p.1 ≤ t :=
  (reach ((vertex_iff _ _).mpr ⟨_,(neighbor_mk (valid _).2.1 _ _).mpr h⟩)).1

theorem forced {t : ℕ} (ht : 1 ≤ t) {q : Point} (h : q ∈ neighbors (S (t+1)) (L (t+1))) :
    q = L t := by
  have hh : L ((t:ℤ)+1) ∉ vertices (S t) := by
    intro w
    have := (reach w).1
    simp [L] at this
  obtain ⟨b,n,u⟩ := parent ht hh h
  have := reach b
  simp only [L,Near,Prod.ext_iff] at n u ⊢
  omega

theorem clearL {t : ℕ} (ht : 2 ≤ t) {q : Point}
    (h : Aim (L t) (L ((t:ℤ)-1)) q) : Clear (S t) (L t) q := by
  rintro ⟨d,o⟩
  rw [opp_mk,mk_swap] at o
  have b := speedS o
  simp only [L,Aim,branchDirs,diag_mk,Bool.and_eq_true,bne_iff_ne] at d h b
  split_ifs at h <;> (try simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h) <;> first | omega | grind

theorem line (t : ℕ) (ht : 2 ≤ t) : neighbors (S t) (L t) = {L ((t:ℤ)-1)} := by
  induction t, ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have dir : Aim (L t) (L ((t:ℤ)-1)) (L (t+1)) := by
      unfold Aim L branchDirs
      split_ifs <;> (try simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]) <;> omega
    have shot : Shoot (S t) (L t) (L (t+1)) := ⟨⟨_,ih,dir⟩,clearL ht dir⟩
    ext q
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Finset.mem_singleton]
    refine ⟨forced (by omega),?_⟩
    rintro rfl
    rw [neighbor_mk (valid _).2.1,nextS (by omega),step,Finset.mem_union,add_iff]
    exact .inr (.inr shot)

theorem linkL {x : ℤ} {t : ℕ} (hx : 2 ≤ x) (ht : x ≤ t) : mkEdge (L x) (L (x-1)) ∈ S t := by
  have h := line x.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at h
  exact monoS (show x.toNat ≤ t by omega)
    ((neighbor_mk (valid _).2.1 _ _).mp (by simp [h]))

theorem whenL {t : ℕ} (ht : 2 ≤ t) {x : ℤ} (hx : 1 ≤ x) (u : Point) :
    neighbors (S t) (L x) = {u} ↔ x = (t:ℤ) ∧ u = L (x-1) := by
  constructor
  · intro a
    have e : mkEdge (L x) u ∈ S t := (neighbor_mk (valid _).2.1 _ _).mp (by simp [a])
    have b := speedS e
    simp only [L] at b
    have z : x = (t:ℤ) := by
      by_contra hn
      have r : L (x+1) ∈ neighbors (S t) (L x) := by
        rw [neighbor_mk (valid _).2.1,mk_swap]
        simpa using linkL (x:=x+1) (t:=t) (by omega) (by omega)
      have l : (if x=1 then ((0,0):Point) else L (x-1)) ∈ neighbors (S t) (L x) := by
        rw [neighbor_mk (valid _).2.1]
        split
        · subst x
          exact monoS (show 1 ≤ t by omega) (by decide +kernel)
        · exact linkL (by omega) (by omega)
      rw [a,Finset.mem_singleton] at l r
      split at l <;> simp [L,Prod.ext_iff] at l r <;> omega
    rw [z,line t ht,Finset.singleton_inj] at a
    exact ⟨z,by rw [z,a]⟩
  · rintro ⟨rfl,rfl⟩
    exact line t ht

theorem blockedL {p q : Point} {t : ℕ} (h : mkEdge p q ∈ S t) (hx : 2 ≤ p.1)
    (lo : p.1 + 2*p.2 = 5) (hi : q.1 + 2*q.2 = 2) : False := by
  have a := edgeNear h
  unfold Near at a
  have b : oppDiag (mkEdge p q) = mkEdge (L p.1) (L (p.1-1)) := by
    rw [opp_mk]
    congr 1 <;> apply Prod.ext <;> dsimp [L] <;> omega
  apply plan h
  rw [b]
  exact ⟨by simp only [diag_mk,Bool.and_eq_true,bne_iff_ne]; omega,linkL hx (speedS h)⟩
end Single

/-! The two regions. The other two are their central reflections. -/
namespace Single
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def A (p : Point) := p.1 + 2*p.2
def B (p : Point) := 2*p.1 + p.2
def Region (m : Bool) (p : Point) : Prop :=
  if m then 3 ≤ A p ∧ 3 ≤ B p
  else A p ≤ 4 ∧ -1 ≤ B p ∧ 2 ≤ p.1-p.2

def Deep (m : Bool) (p : Point) : Prop :=
  if m then 5 ≤ A p ∧ 5 ≤ B p
  else A p ≤ 2 ∧ 1 ≤ B p ∧ 4 ≤ p.1-p.2

def sy (m : Bool) : ℤ := if m then -1 else -2
def T (m : Bool) (p : Point) : Point := (p.1 + dx m, p.2 + sy m)
def U (m : Bool) (p : Point) : Point := (p.1 - dx m, p.2 - sy m)
def Flip (m : Bool) : Point → Point := if m then J else K
def Rev (m : Bool) (p : Point) : Point := if m then J p else (-p.2,-p.1)

theorem flipSym (m) : Sym (Flip m) := by cases m <;> simp [Flip,Sym]
theorem revInv (m) : Function.Involutive (Rev m) := by
  intro p; cases m <;> simp [Rev,J]
theorem revMap (m t) : Maps (G 0 t) (Rev m) := by
  cases m with
  | true => exact symJ _ _
  | false =>
    intro e he
    have a := move (inv 0 t).1 (move (inv 0 t).1 (symJ 0 t _ he))
    exact a

@[simp] theorem to_flip (m p) : T m (Flip m p) = Rev m (T m p) := by
  cases m <;> simp [T,Flip,Rev,J,K,sy,dx,Prod.ext_iff] <;> omega
@[simp] theorem tu (m p) : T m (U m p) = p := by simp [T,U]
@[simp] theorem ut (m p) : U m (T m p) = p := by simp [T,U]
theorem tinj (m) : Function.Injective (T m) := Function.LeftInverse.injective (ut m)
theorem deepRegion {m p} (h : Deep m p) : Region m p := by
  cases m <;> simp [Deep,Region] at * <;> omega
theorem deepFlip {m p} (h : Deep m p) : Deep m (Flip m p) := by
  cases m <;> simp [Deep,A,B,Flip,J,K] at * <;> omega
theorem nearFlip {m p q} (h : Near p q) : Near (Flip m p) (Flip m q) := by
  cases m <;> simp [Near,Flip,J,K] at * <;> omega

theorem clipS {m p q t} (hp : Deep m p) (e : mkEdge p q ∈ S t) :
    if m then 3 ≤ A q else A q ≤ 4 := by
  have v := edgeNear e
  cases m <;> simp [Near,A,B,Deep] at v hp ⊢
  · by_contra h
    rw [mk_swap] at e
    exact blockedL e (by omega) (by omega) (by omega)
  · by_contra h
    exact blockedL e (by omega) (by omega) (by omega)

theorem clipP {m p q t} (hp : Deep m p) (e : mkEdge (T m p) (T m q) ∈ G 0 t) :
    if m then 3 ≤ A q else A q ≤ 4 := by
  have v := adj e
  have j := move (symF _ _) e
  cases m <;> simp [A,B,Deep,T,dx,sy] at v hp ⊢
  · by_contra h
    rw [mk_swap] at j
    apply sep (by omega) j <;> simp only [F,T,dx,sy,if_false,Bool.false_eq_true] <;> omega
  · by_contra h
    apply sep (by omega) j <;> simp only [F,T,dx,sy,if_true] <;> omega

theorem confineS {m p q t} (hp : Deep m p) (e : mkEdge p q ∈ S t) : Region m q := by
  have n := edgeNear e
  have a := clipS hp e
  have b := clipS (deepFlip hp) ((flipSym m).stable t _ _ e)
  cases m <;> simp [Deep,Near,A,B,Region,Flip,J,K] at n a b hp ⊢ <;> omega

theorem confineP {m p q t} (hp : Deep m p) (e : mkEdge (T m p) (T m q) ∈ G 0 t) : Region m q := by
  have n := adj e
  have a := clipP hp e
  have e' := move (revMap m t) e
  rw [← to_flip,← to_flip] at e'
  have b := clipP (deepFlip hp) e'
  cases m <;> simp [Deep,T,A,B,Region,Flip,J,K] at n a b hp ⊢ <;> omega

theorem box {m p q} (hp : Deep m p) (n : Near p q) :
    Region m (p.1,q.2) ∧ Region m (q.1,p.2) := by
  cases m <;> simp [Near,A,B,Deep,Region] at * <;> omega

def MatchAt (m : Bool) (t : ℕ) :=
  ∀ p q, Region m p → Region m q →
    (mkEdge p q ∈ S t ↔ mkEdge (T m p) (T m q) ∈ G 0 (tick m t))

theorem nbr {m t p} (h : MatchAt m t) (hp : Deep m p) (q : Point) :
    q ∈ neighbors (S t) p ↔ T m q ∈ neighbors (G 0 (tick m t)) (T m p) := by
  rw [neighbor_mk (valid _).2.1,neighbor_mk (inv _ _).2.1]
  exact ⟨fun e => (h _ _ (deepRegion hp) (confineS hp e)).mp e,
    fun e => (h _ _ (deepRegion hp) (confineP hp e)).mpr e⟩

theorem deepOne {m t p} (h : MatchAt m t) (hp : Deep m p) (u : Point) :
    neighbors (S t) p = {u} ↔ neighbors (G 0 (tick m t)) (T m p) = {T m u} := by
  constructor
  · intro hn
    ext q
    obtain ⟨v,rfl⟩ := Function.RightInverse.surjective (tu m) q
    rw [← nbr h hp,hn,Finset.mem_singleton,Finset.mem_singleton,(tinj m).eq_iff]
  · intro hn
    ext q
    rw [nbr h hp,hn,Finset.mem_singleton,Finset.mem_singleton,(tinj m).eq_iff]
end Single
