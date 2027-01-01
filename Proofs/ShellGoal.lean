import Base

-- Adapted from @DoyeonKim3604, PR #266994, A194435 (axial shell input).
-- https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a9be4ed30f90dbf56b33f1bf7da81c58718220ff/reductions/oeis-a194435.R1.H2.R1.lean
-- Verified source SHA-256 3a7fd6da6cd491bf67aba11f448868abde45aa9b69e467aa1410873d795fa68b.
-- Use local imports, isolate proof namespaces and retain only H1 in ShellGoal.

-- Credit: @DoyeonKim3604
-- Adjacent clocks for diagonal and axial toothpicks. See LTS #2432561.
-- H1 is the axial shell studied in the A194433 chamber proofs.
namespace OMA.R_oeis_a194435_R1_H2_R1
open OMA.S_oeis_a194435

def H1 : Prop :=
  ∀ P : ℕ → Finset Edge, P 0 = ∅ →
    P 1 = {mkEdge (0,0) (1,0), mkEdge (0,0) (-1,0), mkEdge (0,0) (0,1), mkEdge (0,0) (0,-1)} →
    (∀ n, P (n+2) = step (P (n+1))) →
    ∀ k : ℕ, 1 ≤ k → ∀ v : Point, v ∉ vertices (P (2^k-1-1)) →
    (neighbors (P (2^k-1)) v).card = 1 →
    (|v.1| = ((2^k-1:ℕ):ℤ) ∨ |v.2| = ((2^k-1:ℕ):ℤ))

end OMA.R_oeis_a194435_R1_H2_R1
