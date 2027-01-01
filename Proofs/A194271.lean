import Dyadic
import Shell

/-! Full single-seed theorem. No bounds on the exponent apart from 3 ≤ k.
The graph and the increment are defined in Actual.lean. -/
namespace Toothpicks
open OMA.S_oeis_a194435 hiding structureAt initialCross

/-- Exact location and incoming edge of every fresh tip one round before the count. -/
theorem exposed : ∀ k : ℕ, 3 ≤ k → ∀ p u : Point,
    (p ∉ vertices (graph (2^k)) ∧ neighbors (graph (2^k+1)) p = {u}) ↔
      Single.Sixteen (((2^k:ℕ):ℤ)/2) p u :=
  dyadicTips (shellForPlus Shell.checked)

/-- Omar E. Pol's power-of-two conjecture for OEIS A194271. -/
theorem A194271 : ∀ k : ℕ, 3 ≤ k → a (2^k+2) = 32 :=
  dyadic (shellForPlus Shell.checked)

#print A194271
#print axioms exposed
#print axioms A194271
end Toothpicks
