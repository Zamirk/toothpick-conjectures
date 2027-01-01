import Transfer

namespace Mosaic
open OMA.S_oeis_a194435 hiding structureAt initialCross
open TwoClocks AnalogPlus Single

noncomputable def piece (g : Finset Edge) (r : Point → Prop) : Finset Edge := by
  classical
  exact (addedEdges g).filter fun e => ∃ p q, e = mkEdge p q ∧ r p ∧ Shoot g p q

theorem mem_piece {g : Finset Edge} {r : Point → Prop} {e : Edge} :
    e ∈ piece g r ↔ e ∈ addedEdges g ∧ ∃ p q, e = mkEdge p q ∧ r p ∧ Shoot g p q := by
  classical
  simp only [piece,Finset.mem_filter]

def E (p : Point) := Zone false 0 (T true p)
def N (p : Point) := Zone true 0 (T true p)
def D (p : Point) := Zone true 0 (F (T false p)) ∧ 2 ≤ p.1-p.2

end Mosaic
