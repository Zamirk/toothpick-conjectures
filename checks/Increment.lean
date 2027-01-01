import Actual
/-! An efficient two-generation evaluator for the exact full graph.
The last numeric line is a separate finite calculation, outside the
two formula proofs. -/
namespace Toothpicks
open OMA.S_oeis_a194435 hiding structureAt initialCross

def pairAt : ℕ → Finset Edge × Finset Edge
  | 0 => (graph 0, graph 1)
  | t+1 =>
    let (a,b) := pairAt t
    (b,b ∪ batch a b)

theorem pair_spec (t : ℕ) : pairAt t = (graph t,graph (t+1)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pairAt,ih]
    rfl

def increment (t : ℕ) : ℕ :=
  let (p,q) := pairAt t
  q.card - p.card

theorem increment_spec (t : ℕ) : increment t = a (t+1) := by
  simp only [increment,pair_spec,a,Nat.add_sub_cancel]

#print axioms increment_spec
#eval increment 55
end Toothpicks
