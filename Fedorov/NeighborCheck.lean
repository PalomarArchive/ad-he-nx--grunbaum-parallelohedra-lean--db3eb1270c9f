module

public import Fedorov.Proposition1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Finite incidence checks for the positive-area neighbors in Section 4. -/
namespace Fedorov.Block

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- Componentwise minimum of each of the 38 triples. -/
def low (i : Id) : V := (t i).a ⊓ (t i).b ⊓ (t i).c

theorem lowest : ∀ i, low i ∈ (t i).bag ∧ ∀ v ∈ (t i).bag, low i ≤ v := by decide +kernel

theorem other_side : ∀ i, ∀ v ∈ (t i).bag, ∃ j, i ≠ j ∧ (t i).bag.erase v ⊆ (t j).bag := by
  decide +kernel

theorem shifted_bag : ∀ i j, lattice (low i-low j) → low i-low j ≠ 0 →
    (t i).bag = shift (low i-low j) (t j).bag → low i-low j ∈ shifts := by
  decide +kernel

theorem known_shifts : ∀ l ∈ shifts, lattice l ∧ l ≠ 0 ∧
    ∃ i j, (t i).bag = shift l (t j).bag := by
  let choices : List (Id × Id) :=
    [(1,35),(3,32),(0,18),(4,22),(10,14),(14,10),(22,4),(18,0),(32,3),(35,1)]
  have check : ∀ l ∈ shifts, lattice l ∧ l ≠ 0 ∧
      ∃ p ∈ choices, (t p.1).bag = shift l (t p.2).bag := by unfold choices; decide +kernel
  intro l hl
  obtain ⟨hl,hn,p,_,eq⟩ := check l hl
  exact ⟨hl,hn,_,_,eq⟩

end Fedorov.Block
