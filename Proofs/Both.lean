import A194271
import Identity

/-! The two A194271 conjectures, on the very same single-diagonal graph. -/
namespace Toothpicks
open Mosaic

theorem both :
    (∀ k : ℕ, 3 ≤ k → a (2^k+2) = 32) ∧
    (∀ n : ℕ, 3 ≤ n →
      (a n : ℤ) =
        4 * ((b (n-1) : ℤ) - d n) +
        2 * ((c n : ℤ) - d (n+1)) +
        2 * ((c (n+2) : ℤ) - d (n+1)) + 8) :=
  ⟨A194271, A194271_formula⟩

#print both
#print axioms both
end Toothpicks
