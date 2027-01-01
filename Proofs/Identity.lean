import Actual
import Seams
import ChartCounts
import WedFresh

/-! OEIS A194271, the all-stage identity.
The single-seed increment is the first difference in Actual.lean.
The two independently grown wedge increments are in WedRules.lean.
Arithmetic in the original statement uses integers, since at n = 3
the wide term b(2) - d(3) is negative. -/
namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single

/-- A010694, indexed from zero. -/
def d (n : ℕ) : ℤ := if n%2 = 0 then 2 else 4

theorem periodPair (n : ℕ) : d n + d (n+1) = 6 := by
  unfold d
  split_ifs <;> omega

/-- Subtraction-free count. Four wide wedges and two pairs of narrow
wedges count each of sixteen boundary edges one extra time. -/
theorem corrected (n : ℕ) (hn : 3 ≤ n) :
    Toothpicks.a n + 16 = 4 * b (n-1) + 2 * c n + 2 * c (n+2) := by
  by_cases base : n = 3
  · subst n
    decide +kernel
  obtain ⟨t,rfl⟩ : ∃ t, n = t+1 := ⟨n-1,by omega⟩
  have ht : 3 ≤ t := by omega
  have wide := wideCount (t-1) (by omega)
  have up := narrowCount (t-1) (by omega)
  have down := narrowCount (t+1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at wide
  rw [show t-1+2 = t+1 by omega] at up
  rw [← eastCard t ht] at wide
  rw [← northCard t ht] at up
  rw [← downCard t ht] at down
  rw [Toothpicks.same_count,Nat.add_sub_cancel,wide,up,down]
  have step : Single.a (t+1) = (addedEdges (S t)).card := by
    cases t with
    | zero => omega
    | succ => rfl
  rw [step]
  exact assembly t ht

/-- Omar E. Pol's second question for A194271, in its original form. -/
theorem A194271_formula : ∀ n : ℕ, 3 ≤ n →
    (Toothpicks.a n : ℤ) =
      4 * ((b (n-1) : ℤ) - d n) +
      2 * ((c n : ℤ) - d (n+1)) +
      2 * ((c (n+2) : ℤ) - d (n+1)) + 8 := by
  intro n hn
  have counts := corrected n hn
  have pair := periodPair n
  omega

#print A194271_formula
#print axioms corrected
#print axioms A194271_formula
end Mosaic
