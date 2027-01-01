import WedRules

/-! Agreement of possible emitters inside the sector. The only extra edge
is the initial diagonal of the translated narrow triangle. -/
namespace Mosaic.Sector
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

def Inside (m : Bool) (p : Point) := Zone m 0 p ∨ p = (0,0)

structure Fits (m : Bool) (H : Finset Edge) (t : ℕ) : Prop where
  outer : ∀ e ∈ H, e ∈ G 0 t ∨ (m = true ∧ e = mkEdge (-1,-1) (0,0))
  inner : ∀ p q, Inside m p → Inside m q → mkEdge p q ∈ G 0 t → mkEdge p q ∈ H

variable {m : Bool} {H : Finset Edge} {t : ℕ} {p q : Point}

theorem Fits.canon (h : Fits m H t) : ∀ e ∈ H, Canon e := by
  intro e he
  rcases h.outer _ he with a|⟨_,rfl⟩
  · exact (inv 0 t).2.1 _ a
  · rfl

theorem Fits.back (h : Fits m H t) (hp : Zone m 0 p) (ne : p ≠ (0,0))
    (e : mkEdge p q ∈ H) : mkEdge p q ∈ G 0 t := by
  rcases h.outer _ e with a|⟨rfl,z⟩
  · exact a
  rcases in_mk_edge z with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · simp [Zone] at hp
  · exact (ne rfl).elim

theorem Fits.innerNbr (h : Fits m H t) (hp : Core m 0 p) :
    neighbors H p = neighbors (G 0 t) p := by
  ext q
  rw [neighbor_mk h.canon,neighbor_mk (inv 0 t).2.1]
  constructor
  · apply h.back hp.zone
    rintro rfl
    cases m <;> simp [Core] at hp
  · intro a
    exact h.inner _ _ (.inl hp.zone) (.inl (confined (by omega) hp a)) a

/-- A boundary map is chosen so that the entire staircase is in the sector. -/
def Side (m : Bool) (f : Point → Point) :=
  Wall f ∧ ∀ x : ℤ, 0 ≤ x → Inside m (f (beam 0 x))

theorem right (m : Bool) : Side m id := by
  refine ⟨.inl rfl,?_⟩
  intro x hx
  by_cases a : x = 0
  · subst x; exact .inr rfl
  · left; cases m <;> simp [Zone,beam] <;> omega

theorem lower : Side false F := by
  refine ⟨.inr (.inl rfl),?_⟩
  intro x hx
  by_cases a : x = 0
  · subst x; exact .inr rfl
  · left; simp [Zone,beam,F]; omega

theorem upper : Side true J := by
  refine ⟨.inr (.inr rfl),?_⟩
  intro x hx
  left; simp [Zone,beam,J]; omega

theorem split (hp : Zone m 0 p) (ne : p ≠ (0,0)) :
    Core m 0 p ∨ ∃ f x, Side m f ∧ 1 ≤ x ∧ p = f (beam 0 x) := by
  by_cases hc : Core m 0 p
  · exact .inl hc
  right
  cases m with
  | true =>
    simp [Core,Zone, Prod.ext_iff] at hc hp ne
    by_cases e : p.2 = p.1/2
    · refine ⟨id,p.1,right true,by omega,?_⟩
      apply Prod.ext <;> simp [beam,e]
    · refine ⟨J,p.2,upper,by omega,?_⟩
      apply Prod.ext <;> simp [J,beam]; omega
  | false =>
    simp [Core,Zone] at hc hp
    by_cases e : p.2 = p.1/2
    · refine ⟨id,p.1,right false,by omega,?_⟩
      apply Prod.ext <;> simp [beam,e]
    · refine ⟨F,p.1,lower,by omega,?_⟩
      apply Prod.ext <;> simp [F,beam]; omega

theorem Fits.rayEdge (h : Fits m H t) {f x} (hf : Side m f) (lo : 1 ≤ x) (hi : x ≤ (t:ℤ)) :
    mkEdge (f (beam 0 x)) (f (beam 0 (x-1))) ∈ H :=
  h.inner _ _ (hf.2 _ (by omega)) (hf.2 _ (by omega))
    (move (hf.1.map 0 t) (link (by omega) lo hi))

theorem plusCenter (ht : 1 ≤ t) (u : Point) :
    neighbors (G 0 t) (0,0) ≠ {u} := by
  intro bad
  have a : ((1,0) : Point) ∈ neighbors (G 0 t) (0,0) :=
    (neighbor_mk (inv 0 t).2.1 _ _).mpr (grow ht _ (by decide +kernel))
  have b : ((0,1) : Point) ∈ neighbors (G 0 t) (0,0) :=
    (neighbor_mk (inv 0 t).2.1 _ _).mpr (grow ht _ (by decide +kernel))
  rw [bad, Finset.mem_singleton] at a b
  exact absurd (a.trans b.symm) (by decide)

theorem Fits.center (h : Fits true H t) (ht : 1 ≤ t) (u : Point) :
    neighbors H (0,0) ≠ {u} := by
  intro bad
  have a : ((1,0) : Point) ∈ neighbors H (0,0) := by
    rw [neighbor_mk h.canon, mk_swap]
    exact h.rayEdge (right true) (x:=1) (by omega) (by omega)
  have b : ((0,1) : Point) ∈ neighbors H (0,0) := by
    rw [neighbor_mk h.canon, mk_swap]
    exact h.rayEdge upper (x:=1) (by omega) (by omega)
  rw [bad, Finset.mem_singleton] at a b
  exact absurd (a.trans b.symm) (by decide)

theorem Fits.rayOne (h : Fits m H t) (ht : 1 ≤ t) {f : Point → Point} {x : ℤ}
    (hf : Side m f) (hx : 1 ≤ x) (hp : Zone m 0 (f (beam 0 x)))
    (ne : f (beam 0 x) ≠ (0,0)) (u : Point) :
    neighbors H (f (beam 0 x)) = {u} ↔ neighbors (G 0 t) (f (beam 0 x)) = {u} := by
  rw [wallSingle (by omega) ht (by omega) hf.1]
  have sub : neighbors H (f (beam 0 x)) ⊆ neighbors (G 0 t) (f (beam 0 x)) := by
    intro q a
    rw [neighbor_mk h.canon] at a
    exact (neighbor_mk (inv _ _).2.1 _ _).mpr (h.back hp ne a)
  constructor
  · intro n
    have e := (neighbor_mk (inv _ _).2.1 _ _).mp (sub (show u ∈ _ by simp [n]))
    have b := speed (move (hf.1.map 0 t) e)
    rw [hf.1.inv] at b
    change x ≤ (t:ℤ) at b
    have prev := (neighbor_mk h.canon _ _).mpr (h.rayEdge hf hx b)
    rw [n, Finset.mem_singleton] at prev
    refine ⟨?_,prev.symm⟩
    by_contra hn
    have e' := h.rayEdge hf (x:=x+1) (by omega) (by omega)
    rw [add_sub_cancel_right,mk_swap] at e'
    have nxt := (neighbor_mk h.canon _ _).mpr e'
    rw [n, Finset.mem_singleton] at nxt
    have inj := hf.1.inv.injective (prev.trans nxt.symm)
    have := congrArg Prod.fst inj
    dsimp [beam] at this
    omega
  · rintro ⟨rfl,rfl⟩
    apply Finset.Subset.antisymm
    · rw [← (wallSingle (by omega) ht (by omega : (0:ℤ) ≤ t) hf.1 _).mpr ⟨rfl,rfl⟩]
      exact sub
    · exact Finset.singleton_subset_iff.mpr ((neighbor_mk h.canon _ _).mpr (h.rayEdge hf hx le_rfl))

theorem Fits.one (h : Fits m H t) (ht : 1 ≤ t) (hp : Zone m 0 p) (u : Point) :
    neighbors H p = {u} ↔ neighbors (G 0 t) p = {u} := by
  by_cases z : p = (0,0)
  · subst p
    have hm : m = true := by cases m <;> simp [Zone] at hp ⊢
    subst m
    exact iff_of_false (h.center ht u) (plusCenter ht u)
  rcases split hp z with hc | ⟨f,x,hf,hx,rfl⟩
  · rw [h.innerNbr hc]
  · exact h.rayOne ht hf hx hp z u

end Mosaic.Sector
