module

public import Fedorov.Fine

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Semi
open Set Topology

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- Each row gives the source square and the step in coarse coordinates. -/
def matchesTable : List (Panel × V) :=
  [(⟨.yzx,(4,0,4),4,4⟩,(-1,8,-1)),
  (⟨.xyz,(0,0,8),4,4⟩,(0,0,-2)),
  (⟨.yzx,(4,4,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,8,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,12,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,16,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,20,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,24,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,28,0),4,4⟩,(-1,-1,0)),
  (⟨.yzx,(4,32,0),4,4⟩,(-1,-1,0)),
  (⟨.xzy,(0,36,0),4,4⟩,(0,-9,1)),
  (⟨.xzy,(4,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(4,0,0),4,4⟩,(-1,8,1)),
  (⟨.xyz,(4,0,4),4,4⟩,(-1,8,-1)),
  (⟨.xzy,(8,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(8,0,0),4,4⟩,(-2,7,1)),
  (⟨.xyz,(8,0,4),4,4⟩,(-2,7,-1)),
  (⟨.xzy,(12,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(12,0,0),4,4⟩,(-3,6,1)),
  (⟨.xyz,(12,0,4),4,4⟩,(-3,6,-1)),
  (⟨.xzy,(16,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(16,0,0),4,4⟩,(-4,5,1)),
  (⟨.xyz,(16,0,4),4,4⟩,(-4,5,-1)),
  (⟨.xzy,(20,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(20,0,0),4,4⟩,(-5,4,1)),
  (⟨.xyz,(20,0,4),4,4⟩,(-5,4,-1)),
  (⟨.xzy,(24,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(24,0,0),4,4⟩,(-6,3,1)),
  (⟨.xyz,(24,0,4),4,4⟩,(-6,3,-1)),
  (⟨.xzy,(28,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(28,0,0),4,4⟩,(-7,2,1)),
  (⟨.xyz,(28,0,4),4,4⟩,(-7,2,-1)),
  (⟨.yzx,(36,0,0),4,4⟩,(-9,0,1)),
  (⟨.xzy,(32,0,0),4,4⟩,(-8,1,1)),
  (⟨.xzy,(32,4,0),4,4⟩,(-1,-1,0)),
  (⟨.xyz,(32,0,0),4,4⟩,(-8,1,1)),
  (⟨.xyz,(32,0,4),4,4⟩,(-8,1,-1))]

abbrev Row := Fin 37
abbrev Ix := Row × TileIx
abbrev Tag := Ix × Bool

def src (i : Row) : Panel := (matchesTable[i.val]?.getD (⟨.xyz,0,4,4⟩,0)).1
def delta (i : Row) : V := (matchesTable[i.val]?.getD (⟨.xyz,0,4,4⟩,0)).2
def step (i : Row) := four (delta i)
def sq (i : Row) (b : Bool) : Panel :=
  if b then {src i with p := step i + (src i).p} else src i

def facet (i : Tag) := fine (sq i.1.1 i.2) i.1.2

theorem sizes : ∀ i b, (sq i b).w = 4 ∧ (sq i b).h = 4 := by decide +kernel
theorem steps : ∀ i, res (delta i) = 0 := by decide +kernel
theorem listed : ∀ s ∈ squares, ∃ i b, sq i b = s := by decide +kernel
theorem occurs : ∀ i b, sq i b ∈ squares := by decide +kernel

theorem facets : frontier K = ⋃ i, region (facet i).bag := by
  ext x
  rw [square_boundary]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨i,b,rfl⟩ := listed s hs
    obtain ⟨j,hj⟩ := (fine_area (sizes i b).1 (sizes i b).2).mp hx
    exact mem_iUnion.mpr ⟨((i,j),b),hj⟩
  · intro hx
    obtain ⟨⟨⟨i,j⟩,b⟩,h⟩ := mem_iUnion.mp hx
    exact ⟨_,occurs i b,(fine_area (sizes i b).1 (sizes i b).2).mpr ⟨j,h⟩⟩

theorem reg (i) : Regular (facet i).bag := fine_reg _ _
theorem sz (i) : (facet i).bag.card = 3 := fine_size _ _

theorem mate_bag (i : Ix) :
    (facet (i,true)).bag = shift (step i.1) (facet (i,false)).bag := by
  rcases i with ⟨i,j⟩
  simp [facet,fine,sq,half,lower,Cell.vert,Panel.part,Triple.bag,shift,add_assoc]

def stepsSet := Finset.univ.image step

theorem step_count : stepsSet.card = 20 := by decide +kernel
theorem step_sign : ∀ u ∈ stepsSet, ∀ v ∈ stepsSet, u ≠ -v := by decide +kernel
theorem period (i : Ix) : L (step i.1) := ⟨_,steps i.1,rfl⟩

end Fedorov.Semi
