import Partition

/-! Each boundary strip in the wide sector has exactly one source.
Both of its branches survive. They belong to the neighboring narrow
sector too, so count them only on the narrow side. -/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

private theorem twoArms (t : ℕ) (r : Point → Prop) (p u : Point)
    (shots : ∀ v w, r v ∧ Shoot (S t) v w ↔ v = p ∧ Aim p u w) :
    size t r = 2 := by
  let dirs := (branchDirs (p.1-u.1,p.2-u.2)).toFinset
  let armEdge := fun b : Point => mkEdge p (p.1+b.1,p.2+b.2)
  have eq : piece (S t) r = dirs.image armEdge := by
    ext e
    rw [mem_piece,Finset.mem_image]
    constructor
    · rintro ⟨_,v,w,rfl,h,k⟩
      obtain ⟨rfl,a⟩ := (shots v w).mp ⟨h,k⟩
      exact ⟨_,List.mem_toFinset.mpr a,by simp [armEdge]⟩
    · rintro ⟨b,h,rfl⟩
      have a : Aim p u (p.1+b.1,p.2+b.2) := by
        simpa [Aim] using List.mem_toFinset.mp h
      obtain ⟨v,j⟩ := (shots _ _).mpr ⟨rfl,a⟩
      exact ⟨add_iff.mpr (.inl j),_,_,rfl,v,j⟩
  have inj : Set.InjOn armEdge ↑dirs := by
    intro b _ c _ h
    rcases in_mk_edge h with ⟨_,g⟩|⟨g,i⟩ <;> simp only [Prod.ext_iff] at * <;> omega
  unfold size
  rw [eq,Finset.card_image_of_injOn inj]
  unfold dirs
  rw [List.toFinset_card_of_nodup]
  · unfold branchDirs; split_ifs <;> rfl
  · unfold branchDirs; split_ifs <;> simp [Prod.ext_iff]; omega

/-- After translation both strips are standard boundary paths of the plus seed. -/
private theorem stripCount (t : ℕ) (ht : 3 ≤ t) (r : Point → Prop)
    (f : Point → Point) (wall : Wall f)
    (incl : ∀ v, r v → E v)
    (path : ∀ v, r v → ∃ i : ℤ, 0 ≤ i ∧ T true v = f (beam 0 i))
    (endpt : r (U true (f (beam 0 ((t:ℤ)-1))))) : size t r = 2 := by
  let i := ((t:ℤ)-1)
  let p := U true (f (beam 0 i))
  let u := U true (f (beam 0 (i-1)))
  have time : (tick true t : ℤ) = i := by simp [i,tick]; omega
  have pos := tick_pos true (show 2 ≤ t by omega)
  have same := matchesAll true t (by omega)
  apply twoArms t r p u
  intro v w
  constructor
  · rintro ⟨hr,a⟩
    have h := (Single.shot (by omega) same (east_region (incl v hr)) w).mp a
    obtain ⟨j,hj,b⟩ := path v hr
    rw [b] at h
    obtain ⟨z,n,dir⟩ := h.1
    obtain ⟨g,e⟩ := (wallSingle (by omega) pos hj wall z).mp n
    rw [time] at g
    subst j
    subst z
    have vp : v = p := by
      unfold p
      rw [← b,ut]
    refine ⟨vp,?_⟩
    rw [← b, vp, show f (beam 0 (i-1)) = T true u by simp [u]] at dir
    simpa [Aim,T] using dir
  · rintro ⟨rfl,h⟩
    have a : Arm (G 0 (tick true t)) (f (beam 0 i)) (T true w) := by
      refine ⟨f (beam 0 (i-1)),(wallSingle (by omega) pos (by unfold i;omega) wall _).mpr
        ⟨time.symm,rfl⟩,?_⟩
      have d : Aim (T true p) (T true u) (T true w) := by simpa [Aim,T] using h
      simpa only [p,u,tu] using d
    refine ⟨endpt,(Single.shot (by omega) same (east_region (incl p endpt)) w).mpr ?_⟩
    rw [show T true p = f (beam 0 i) by simp [p]]
    exact ⟨a,wallClear (by omega) pos (by unfold i;omega) wall a⟩

theorem upperCount (t : ℕ) (ht : 3 ≤ t) : size t Upper = 2 := by
  apply stripCount t ht Upper id (.inl rfl) (fun _ a => a.1)
  · intro v h
    rw [upper_iff] at h
    refine ⟨v.1-1,by omega,?_⟩
    simp [T,dx,sy,beam,Prod.ext_iff]; omega
  · simp [upper_iff,U,dx,sy,beam]; omega

theorem lowerCount (t : ℕ) (ht : 3 ≤ t) : size t Lower = 2 := by
  apply stripCount t ht Lower F (.inr (.inl rfl)) (fun _ a => a.1)
  · intro v h
    rw [lower_iff] at h
    refine ⟨v.1-1,by omega,?_⟩
    simp [T,dx,sy,beam,Prod.ext_iff,F]; omega
  · simp [lower_iff,U,dx,sy,beam,F]; omega

theorem assembly (t : ℕ) (ht : 3 ≤ t) :
    (addedEdges (S t)).card + 16 = 4 * size t E + 2 * size t N + 2 * size t D := by
  rw [partition t ht,eastSplit t ht,upperCount t ht,lowerCount t ht]
  omega

#print axioms assembly
end Mosaic
