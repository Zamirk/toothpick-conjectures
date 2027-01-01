import WedRules
open Mosaic OMA.S_oeis_a194435

-- Direct finite checks of the actual increments.
#eval (List.range 15).map b
#eval (List.range 15).map c

-- Evaluate each step once to extend the same check to all listed terms.
def wedgeCounts (m : Bool) (n : ℕ) : List ℕ := Id.run do
  let mut h := wedge m 1
  let mut l := [0, h.card]
  for _ in [:n-1] do
    let old := h.card
    h := h ∪ wedgeAdded m h
    l := l ++ [h.card - old]
  return l

#eval IO.println (String.intercalate "," ((wedgeCounts false 68).map toString))
#eval IO.println (String.intercalate "," ((wedgeCounts true 67).map toString))
