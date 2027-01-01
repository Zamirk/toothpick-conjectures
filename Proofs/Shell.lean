import Shell11
import Shell12
import Shell13
import Shell2
import Shell3
import Shell4

-- Compose the two reductions and six chamber proofs from PR #266994.
theorem Shell.checked : OMA.R_oeis_a194435_R1_H2_R1.H1 :=
  OMA.R_oeis_a194435_R1_H2_R1_H1_R1.main
    (OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1.main
       Shell11.solved Shell12.solved Shell13.solved)
    Shell2.solved Shell3.solved Shell4.solved

#print axioms Shell.checked
