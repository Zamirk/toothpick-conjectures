import Actual
import Count
import ShellGoal

/-! The exact reduction to the independently checked axial theorem. -/
namespace Toothpicks
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks

/-- Pin down the auxiliary seed and time convention in the shell input. -/
theorem shellForPlus (proof : OMA.R_oeis_a194435_R1_H2_R1.H1) : PlusShell :=
  proof (G 0) rfl rfl (fun _ => rfl)

theorem sizes {k : ℕ} (hk : 3 ≤ k) :
    4 ≤ ((2^k:ℕ):ℤ)/2 ∧ ((2^k:ℕ):ℤ) = 2*(((2^k:ℕ):ℤ)/2) := by
  have b : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by omega : 0 < 2) hk
  have e := powerEven (show 1 ≤ k by omega)
  omega

theorem dyadicTips (shell : PlusShell) (k : ℕ) (hk : 3 ≤ k) (p u : Point) :
    (p ∉ vertices (graph (2^k)) ∧ neighbors (graph (2^k+1)) p = {u}) ↔
      Single.Sixteen (((2^k:ℕ):ℤ)/2) p u := by
  rw [same_graph,same_graph]
  exact Single.classify shell rfl hk (sizes hk).1 (sizes hk).2 p u

theorem dyadic (shell : PlusShell) (k : ℕ) (hk : 3 ≤ k) : a (2^k+2) = 32 := by
  rw [same_count,Single.a]
  apply Single.count _ (Single.S (2^k)) _ (sizes hk).1
  · intro p u
    exact Single.classify shell rfl hk (sizes hk).1 (sizes hk).2 p u
  · intro p u hn q hq he
    have h : Arm (Single.S (2^k+1)) p q := ⟨u,hn,hq⟩
    exact (Single.profile (2^k)).1 p _ h.prop he

#print axioms dyadic
end Toothpicks
