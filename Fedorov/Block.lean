module

public import Fedorov.Tiling

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Block
open Set

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def chain : List Cell :=
  [⟨(-1,-1,-2), .xzy⟩,
  ⟨(0,-1,-2), .zyx⟩,
  ⟨(0,-1,-1), .yxz⟩,
  ⟨(0,-1,-1), .yzx⟩,
  ⟨(0,0,-1), .zxy⟩,
  ⟨(0,0,0), .xyz⟩,
  ⟨(0,0,0), .xzy⟩,
  ⟨(1,0,0), .zyx⟩,
  ⟨(1,0,1), .yxz⟩,
  ⟨(1,0,1), .yzx⟩,
  ⟨(1,1,1), .zxy⟩,
  ⟨(1,1,2), .xyz⟩,
  ⟨(1,1,2), .xzy⟩,
  ⟨(2,1,2), .zyx⟩,
  ⟨(2,1,3), .yxz⟩,
  ⟨(2,1,3), .yzx⟩,
  ⟨(2,2,3), .zxy⟩,
  ⟨(2,2,4), .xyz⟩]

def surface : List Bag :=
  [{(-1,-1,-2),(0,-1,-2),(0,-1,-1)},
  {(-1,-1,-2),(0,-1,-2),(0,0,-1)},
  {(-1,-1,-2),(0,-1,-1),(0,0,-1)},
  {(0,-1,-2),(0,-1,-1),(1,0,-1)},
  {(0,-1,-2),(0,0,-1),(1,0,-1)},
  {(0,-1,-1),(1,0,-1),(1,0,0)},
  {(0,0,-1),(1,0,-1),(1,0,0)},
  {(0,-1,-1),(0,0,-1),(0,0,0)},
  {(0,-1,-1),(0,0,0),(1,0,0)},
  {(0,0,-1),(0,0,0),(1,1,0)},
  {(0,0,-1),(1,0,0),(1,1,0)},
  {(0,0,0),(1,1,0),(1,1,1)},
  {(1,0,0),(1,1,0),(1,1,1)},
  {(0,0,0),(1,0,0),(1,0,1)},
  {(0,0,0),(1,0,1),(1,1,1)},
  {(1,0,0),(1,0,1),(2,1,1)},
  {(1,0,0),(1,1,1),(2,1,1)},
  {(1,0,1),(2,1,1),(2,1,2)},
  {(1,1,1),(2,1,1),(2,1,2)},
  {(1,0,1),(1,1,1),(1,1,2)},
  {(1,0,1),(1,1,2),(2,1,2)},
  {(1,1,1),(1,1,2),(2,2,2)},
  {(1,1,1),(2,1,2),(2,2,2)},
  {(1,1,2),(2,2,2),(2,2,3)},
  {(2,1,2),(2,2,2),(2,2,3)},
  {(1,1,2),(2,1,2),(2,1,3)},
  {(1,1,2),(2,1,3),(2,2,3)},
  {(2,1,2),(2,1,3),(3,2,3)},
  {(2,1,2),(2,2,3),(3,2,3)},
  {(2,1,3),(3,2,3),(3,2,4)},
  {(2,2,3),(3,2,3),(3,2,4)},
  {(2,1,3),(2,2,3),(2,2,4)},
  {(2,1,3),(2,2,4),(3,2,4)},
  {(2,2,3),(2,2,4),(3,3,4)},
  {(2,2,3),(3,2,4),(3,3,4)},
  {(2,2,4),(3,2,4),(3,3,5)},
  {(2,2,4),(3,3,4),(3,3,5)},
  {(3,2,4),(3,3,4),(3,3,5)}]

def residue (v : V) : ℤ := (v.1 + 2*v.2.1 + 2*v.2.2) % 3
def lattice (v : V) : Prop := residue v = 0

instance (v : V) : Decidable (lattice v) := inferInstanceAs (Decidable (residue v = 0))

theorem cover : Cover lattice chain := by
  constructor
  · decide
  · intro l m hl hm
    simp only [lattice,residue,Prod.fst_sub,Prod.snd_sub] at *
    omega
  · intro c
    have tab : ∀ i : Fin 3, ∀ o : Order, ∃ t ∈ chain, o = t.ord ∧ (i.val:ℤ) = residue t.base := by decide +kernel
    have h : 0 ≤ residue c.base ∧ residue c.base < 3 := by unfold residue; omega
    obtain ⟨t,ht,ho,hr⟩ := tab ⟨(residue c.base).toNat, by omega⟩ c.ord
    refine ⟨t,ht,ho,?_⟩
    simp only [lattice,residue,Prod.fst_sub,Prod.snd_sub] at hr ⊢
    omega

theorem size : ∀ f ∈ surface, f.card = 3 := by decide +kernel
theorem small : ∀ f ∈ surface, f.card < 4 :=
  fun f hf => by rw [size f hf]; decide

private def row (t : Cell) : Prop :=
  ∀ u ∈ chain, ∀ a ∈ t.bag, ∀ b ∈ u.bag,
    lattice (a-b) → a-b ≠ 0 → ∃ f ∈ surface, t.bag ∩ shift (a-b) u.bag ⊆ f

/-- Each row uses only a short list of candidate surface triangles.
The check still quantifies over every possible neighboring cell and shift. -/
private theorem short_row (t : Cell) (I : List (Fin 38))
    (h : ∀ u ∈ chain, ∀ a ∈ t.bag, ∀ b ∈ u.bag, lattice (a-b) → a-b ≠ 0 →
      ∃ i ∈ I, ∀ v ∈ t.bag, v ∈ surface.get i ∨ v-(a-b) ∉ u.bag) : row t := by
  intro u hu a ha b hb hl hn
  obtain ⟨i,_,hi⟩ := h u hu a ha b hb hl hn
  refine ⟨surface.get i,List.get_mem _ _,?_⟩
  intro v hv
  obtain ⟨hm,hv⟩ := Finset.mem_inter.mp hv
  exact (hi v hm).resolve_right (fun k => k (mem_shift.mp hv))

private theorem row0 : row ⟨(-1,-1,-2), .xzy⟩ :=
  short_row _ [0, 1, 2] (by decide +kernel)
private theorem row1 : row ⟨(0,-1,-2), .zyx⟩ :=
  short_row _ [3, 4, 2] (by decide +kernel)
private theorem row2 : row ⟨(0,-1,-1), .yxz⟩ :=
  short_row _ [5, 6, 2] (by decide +kernel)
private theorem row3 : row ⟨(0,-1,-1), .yzx⟩ :=
  short_row _ [7, 8, 6] (by decide +kernel)
private theorem row4 : row ⟨(0,0,-1), .zxy⟩ :=
  short_row _ [9, 10, 8] (by decide +kernel)
private theorem row5 : row ⟨(0,0,0), .xyz⟩ :=
  short_row _ [11, 12, 8] (by decide +kernel)
private theorem row6 : row ⟨(0,0,0), .xzy⟩ :=
  short_row _ [13, 14, 12] (by decide +kernel)
private theorem row7 : row ⟨(1,0,0), .zyx⟩ :=
  short_row _ [15, 16, 14] (by decide +kernel)
private theorem row8 : row ⟨(1,0,1), .yxz⟩ :=
  short_row _ [17, 18, 14] (by decide +kernel)
private theorem row9 : row ⟨(1,0,1), .yzx⟩ :=
  short_row _ [19, 20, 18] (by decide +kernel)
private theorem row10 : row ⟨(1,1,1), .zxy⟩ :=
  short_row _ [21, 22, 20] (by decide +kernel)
private theorem row11 : row ⟨(1,1,2), .xyz⟩ :=
  short_row _ [23, 24, 20] (by decide +kernel)
private theorem row12 : row ⟨(1,1,2), .xzy⟩ :=
  short_row _ [25, 26, 24] (by decide +kernel)
private theorem row13 : row ⟨(2,1,2), .zyx⟩ :=
  short_row _ [27, 28, 26] (by decide +kernel)
private theorem row14 : row ⟨(2,1,3), .yxz⟩ :=
  short_row _ [29, 30, 26] (by decide +kernel)
private theorem row15 : row ⟨(2,1,3), .yzx⟩ :=
  short_row _ [31, 32, 30] (by decide +kernel)
private theorem row16 : row ⟨(2,2,3), .zxy⟩ :=
  short_row _ [33, 34, 32] (by decide +kernel)
private theorem row17 : row ⟨(2,2,4), .xyz⟩ :=
  short_row _ [35, 36, 37] (by decide +kernel)

theorem contacts : Contacts lattice chain surface := by
  change ∀ t ∈ chain, row t
  simp only [chain,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
  refine ⟨row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17⟩

def shifts : List V := [(-3,-3,-6),
  (-2,-3,-5),
  (-2,-2,-3),
  (-1,-1,-3),
  (-1,0,-1),
  (1,0,1),
  (1,1,3),
  (2,2,3),
  (2,3,5),
  (3,3,6)]
theorem exposed : Exposed lattice chain surface := by
  have check : ∀ f ∈ surface, (∃ t ∈ chain, f ⊆ t.bag) ∧
      ∃ l ∈ shifts, lattice l ∧ l ≠ 0 ∧ ∃ t ∈ chain, f ⊆ shift l t.bag := by decide +kernel
  intro f hf
  obtain ⟨ht,l,_,hl,hz,hu⟩ := check f hf
  exact ⟨ht,l,hl,hz,hu⟩

def K := solid chain

theorem tiles : Tiles lattice K := tiling cover contacts small
theorem front : frontier K = carrier surface := boundary cover contacts small exposed

end Fedorov.Block
