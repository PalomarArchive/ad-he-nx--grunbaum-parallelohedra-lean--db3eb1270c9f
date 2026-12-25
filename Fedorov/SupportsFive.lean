module

public import Fedorov.Incidence

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Face and adjacency checks independent of the cube minor tables.
Each supporting plane record contains three noncollinear witnesses. -/
namespace Fedorov

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

private def boxW : List V := [(0,0,0),
  (0,0,1),
  (0,1,0),
  (0,1,1),
  (1,0,0),
  (1,0,1),
  (1,1,0),
  (1,1,1)]

private def boxF : List Cap :=
  [⟨(-1,0,0),0,(0,0,0),(0,0,1),(0,1,0)⟩,
  ⟨(0,-1,0),0,(0,0,0),(0,0,1),(1,0,0)⟩,
  ⟨(0,0,-1),0,(0,0,0),(0,1,0),(1,0,0)⟩,
  ⟨(0,0,1),1,(0,0,1),(0,1,1),(1,0,1)⟩,
  ⟨(0,1,0),1,(0,1,0),(0,1,1),(1,1,0)⟩,
  ⟨(1,0,0),1,(1,0,0),(1,0,1),(1,1,0)⟩]

private theorem boxLine0 : RowTest (directions .box) boxF boxW (0,0,0)
    [(0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,0),(0,0,1),(0,1,0),(0,0,1)] := by decide +kernel
private theorem boxLine1 : RowTest (directions .box) boxF boxW (0,0,1)
    [(0,0,1),(0,0,1),(0,0,0),(0,0,1),(0,0,0),(0,0,1),(0,0,0),(0,1,1)] := by decide +kernel
private theorem boxLine2 : RowTest (directions .box) boxF boxW (0,1,0)
    [(0,1,0),(0,0,0),(0,1,0),(0,1,0),(0,0,0),(0,0,0),(0,1,0),(0,1,1)] := by decide +kernel
private theorem boxLine3 : RowTest (directions .box) boxF boxW (0,1,1)
    [(0,0,1),(0,1,1),(0,1,1),(0,1,1),(0,0,0),(0,0,1),(0,1,0),(0,1,1)] := by decide +kernel
private theorem boxLine4 : RowTest (directions .box) boxF boxW (1,0,0)
    [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(1,0,0),(1,0,0),(1,0,0),(1,0,1)] := by decide +kernel
private theorem boxLine5 : RowTest (directions .box) boxF boxW (1,0,1)
    [(0,0,1),(1,0,1),(0,0,0),(0,0,1),(1,0,1),(1,0,1),(1,0,0),(1,0,1)] := by decide +kernel
private theorem boxLine6 : RowTest (directions .box) boxF boxW (1,1,0)
    [(0,1,0),(0,0,0),(1,1,0),(0,1,0),(1,1,0),(1,0,0),(1,1,0),(1,1,0)] := by decide +kernel
private theorem boxLine7 : RowTest (directions .box) boxF boxW (1,1,1)
    [(0,0,1),(0,1,1),(0,1,1),(1,1,1),(1,0,1),(1,1,1),(1,1,1),(1,1,1)] := by decide +kernel

private theorem boxProof : IncidenceCheck (directions .box) boxW boxF := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · let row := fun a => ∀ b ∈ boxW, CheckedPair (directions .box) boxF a b
    change ∀ a ∈ boxW, row a
    simp only [boxW,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨boxLine0.sound,boxLine1.sound,boxLine2.sound,boxLine3.sound,boxLine4.sound,boxLine5.sound,boxLine6.sound,boxLine7.sound⟩

private def prismW : List V := [(0,0,0),
  (0,0,1),
  (0,1,0),
  (0,1,1),
  (1,0,0),
  (1,0,1),
  (1,2,0),
  (1,2,1),
  (2,1,0),
  (2,1,1),
  (2,2,0),
  (2,2,1)]

private def prismF : List Cap :=
  [⟨(-1,0,0),0,(0,0,0),(0,0,1),(0,1,0)⟩,
  ⟨(-1,1,0),1,(0,1,0),(0,1,1),(1,2,0)⟩,
  ⟨(0,-1,0),0,(0,0,0),(0,0,1),(1,0,0)⟩,
  ⟨(0,0,-1),0,(0,0,0),(0,1,0),(1,0,0)⟩,
  ⟨(0,0,1),1,(0,0,1),(0,1,1),(1,0,1)⟩,
  ⟨(0,1,0),2,(1,2,0),(1,2,1),(2,2,0)⟩,
  ⟨(1,-1,0),1,(1,0,0),(1,0,1),(2,1,0)⟩,
  ⟨(1,0,0),2,(2,1,0),(2,1,1),(2,2,0)⟩]

private theorem prismLine0 : RowTest (directions .prism) prismF prismW (0,0,0)
    [(0,0,0),(0,0,0),(0,0,0),(0,0,1),(0,0,0),(0,0,1),(0,1,0),(0,0,1),(1,0,0),(0,0,1),(0,1,0),(0,0,1)] := by decide +kernel
private theorem prismLine1 : RowTest (directions .prism) prismF prismW (0,0,1)
    [(0,0,1),(0,0,1),(0,0,0),(0,0,1),(0,0,0),(0,0,1),(0,0,0),(0,1,1),(0,0,0),(1,0,1),(0,0,0),(0,1,1)] := by decide +kernel
private theorem prismLine2 : RowTest (directions .prism) prismF prismW (0,1,0)
    [(0,1,0),(0,0,0),(0,1,0),(0,1,0),(0,0,0),(0,0,0),(0,1,0),(0,1,1),(0,0,0),(0,0,0),(1,1,0),(0,1,1)] := by decide +kernel
private theorem prismLine3 : RowTest (directions .prism) prismF prismW (0,1,1)
    [(0,0,1),(0,1,1),(0,1,1),(0,1,1),(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,0,0),(0,0,1),(0,1,0),(1,1,1)] := by decide +kernel
private theorem prismLine4 : RowTest (directions .prism) prismF prismW (1,0,0)
    [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(1,0,0),(1,0,0),(0,0,0),(0,0,0),(1,0,0),(1,0,1),(1,1,0),(1,0,1)] := by decide +kernel
private theorem prismLine5 : RowTest (directions .prism) prismF prismW (1,0,1)
    [(0,0,1),(1,0,1),(0,0,0),(0,0,1),(1,0,1),(1,0,1),(0,0,0),(0,0,1),(1,0,0),(1,0,1),(1,0,0),(1,1,1)] := by decide +kernel
private theorem prismLine6 : RowTest (directions .prism) prismF prismW (1,2,0)
    [(0,1,0),(0,0,0),(1,2,0),(0,1,0),(0,0,0),(0,0,0),(1,2,0),(1,2,0),(1,1,0),(1,1,0),(1,2,0),(1,2,1)] := by decide +kernel
private theorem prismLine7 : RowTest (directions .prism) prismF prismW (1,2,1)
    [(0,0,1),(0,1,1),(0,1,1),(1,2,1),(0,0,0),(0,0,1),(1,2,1),(1,2,1),(1,1,0),(1,1,1),(1,2,0),(1,2,1)] := by decide +kernel
private theorem prismLine8 : RowTest (directions .prism) prismF prismW (2,1,0)
    [(1,0,0),(0,0,0),(0,0,0),(0,0,0),(2,1,0),(1,0,0),(1,1,0),(1,1,0),(2,1,0),(2,1,0),(2,1,0),(2,1,1)] := by decide +kernel
private theorem prismLine9 : RowTest (directions .prism) prismF prismW (2,1,1)
    [(0,0,1),(1,0,1),(0,0,0),(0,0,1),(1,0,1),(2,1,1),(1,1,0),(1,1,1),(2,1,1),(2,1,1),(2,1,0),(2,1,1)] := by decide +kernel
private theorem prismLine10 : RowTest (directions .prism) prismF prismW (2,2,0)
    [(0,1,0),(0,0,0),(1,1,0),(0,1,0),(1,1,0),(1,0,0),(2,2,0),(1,2,0),(2,2,0),(2,1,0),(2,2,0),(2,2,0)] := by decide +kernel
private theorem prismLine11 : RowTest (directions .prism) prismF prismW (2,2,1)
    [(0,0,1),(0,1,1),(0,1,1),(1,1,1),(1,0,1),(1,1,1),(1,2,1),(2,2,1),(2,1,1),(2,2,1),(2,2,1),(2,2,1)] := by decide +kernel

private theorem prismProof : IncidenceCheck (directions .prism) prismW prismF := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · let row := fun a => ∀ b ∈ prismW, CheckedPair (directions .prism) prismF a b
    change ∀ a ∈ prismW, row a
    simp only [prismW,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨prismLine0.sound,prismLine1.sound,prismLine2.sound,prismLine3.sound,prismLine4.sound,prismLine5.sound,prismLine6.sound,prismLine7.sound,prismLine8.sound,prismLine9.sound,prismLine10.sound,prismLine11.sound⟩

private def rhombicW : List V := [(-1,1,1),
  (0,0,0),
  (0,0,2),
  (0,2,0),
  (0,2,2),
  (1,-1,1),
  (1,1,-1),
  (1,1,3),
  (1,3,1),
  (2,0,0),
  (2,0,2),
  (2,2,0),
  (2,2,2),
  (3,1,1)]

private def rhombicF : List Cap :=
  [⟨(-1,-1,0),0,(-1,1,1),(0,0,0),(0,0,2)⟩,
  ⟨(-1,0,-1),0,(-1,1,1),(0,0,0),(0,2,0)⟩,
  ⟨(-1,0,1),2,(-1,1,1),(0,0,2),(0,2,2)⟩,
  ⟨(-1,1,0),2,(-1,1,1),(0,2,0),(0,2,2)⟩,
  ⟨(0,-1,-1),0,(0,0,0),(1,-1,1),(1,1,-1)⟩,
  ⟨(0,-1,1),2,(0,0,2),(1,-1,1),(1,1,3)⟩,
  ⟨(0,1,-1),2,(0,2,0),(1,1,-1),(1,3,1)⟩,
  ⟨(0,1,1),4,(0,2,2),(1,1,3),(1,3,1)⟩,
  ⟨(1,-1,0),2,(1,-1,1),(2,0,0),(2,0,2)⟩,
  ⟨(1,0,-1),2,(1,1,-1),(2,0,0),(2,2,0)⟩,
  ⟨(1,0,1),4,(1,1,3),(2,0,2),(2,2,2)⟩,
  ⟨(1,1,0),4,(1,3,1),(2,2,0),(2,2,2)⟩]

private theorem rhombicLine0 : RowTest (directions .rhombic) rhombicF rhombicW (-1,1,1)
    [(-1,1,1),(-1,1,1),(-1,1,1),(-1,1,1),(-1,1,1),(0,0,0),(0,0,0),(0,0,2),(0,2,0),(0,0,0),(0,0,0),(0,0,0),(0,0,2),(0,0,0)] := by decide +kernel
private theorem rhombicLine1 : RowTest (directions .rhombic) rhombicF rhombicW (0,0,0)
    [(0,0,0),(0,0,0),(-1,1,1),(-1,1,1),(-1,1,1),(0,0,0),(0,0,0),(-1,1,1),(-1,1,1),(1,-1,1),(0,0,2),(0,2,0),(-1,1,1),(1,-1,1)] := by decide +kernel
private theorem rhombicLine2 : RowTest (directions .rhombic) rhombicF rhombicW (0,0,2)
    [(0,0,2),(-1,1,1),(0,0,2),(-1,1,1),(-1,1,1),(0,0,2),(-1,1,1),(0,0,2),(-1,1,1),(0,0,0),(1,-1,1),(-1,1,1),(0,2,2),(1,-1,1)] := by decide +kernel
private theorem rhombicLine3 : RowTest (directions .rhombic) rhombicF rhombicW (0,2,0)
    [(0,2,0),(-1,1,1),(-1,1,1),(0,2,0),(-1,1,1),(-1,1,1),(0,2,0),(-1,1,1),(0,2,0),(0,0,0),(-1,1,1),(1,1,-1),(0,2,2),(1,1,-1)] := by decide +kernel
private theorem rhombicLine4 : RowTest (directions .rhombic) rhombicF rhombicW (0,2,2)
    [(0,2,2),(-1,1,1),(-1,1,1),(-1,1,1),(0,2,2),(-1,1,1),(-1,1,1),(0,2,2),(0,2,2),(-1,1,1),(0,0,2),(0,2,0),(1,1,3),(1,1,1)] := by decide +kernel
private theorem rhombicLine5 : RowTest (directions .rhombic) rhombicF rhombicW (1,-1,1)
    [(0,0,0),(1,-1,1),(1,-1,1),(-1,1,1),(-1,1,1),(1,-1,1),(0,0,0),(0,0,2),(-1,1,1),(1,-1,1),(1,-1,1),(0,0,0),(0,0,2),(2,0,0)] := by decide +kernel
private theorem rhombicLine6 : RowTest (directions .rhombic) rhombicF rhombicW (1,1,-1)
    [(0,0,0),(1,1,-1),(-1,1,1),(1,1,-1),(-1,1,1),(0,0,0),(1,1,-1),(-1,1,1),(0,2,0),(1,1,-1),(0,0,0),(1,1,-1),(0,2,0),(2,0,0)] := by decide +kernel
private theorem rhombicLine7 : RowTest (directions .rhombic) rhombicF rhombicW (1,1,3)
    [(0,0,2),(-1,1,1),(1,1,3),(-1,1,1),(1,1,3),(0,0,2),(-1,1,1),(1,1,3),(0,2,2),(0,0,2),(1,1,3),(0,2,2),(1,1,3),(2,0,2)] := by decide +kernel
private theorem rhombicLine8 : RowTest (directions .rhombic) rhombicF rhombicW (1,3,1)
    [(0,2,0),(-1,1,1),(-1,1,1),(1,3,1),(1,3,1),(-1,1,1),(0,2,0),(0,2,2),(1,3,1),(0,2,0),(0,2,2),(1,3,1),(1,3,1),(2,2,0)] := by decide +kernel
private theorem rhombicLine9 : RowTest (directions .rhombic) rhombicF rhombicW (2,0,0)
    [(0,0,0),(1,-1,1),(0,0,0),(0,0,0),(-1,1,1),(2,0,0),(2,0,0),(0,0,2),(0,2,0),(2,0,0),(1,-1,1),(1,1,-1),(1,1,1),(2,0,0)] := by decide +kernel
private theorem rhombicLine10 : RowTest (directions .rhombic) rhombicF rhombicW (2,0,2)
    [(0,0,0),(0,0,2),(1,-1,1),(-1,1,1),(0,0,2),(2,0,2),(0,0,0),(2,0,2),(0,2,2),(1,-1,1),(2,0,2),(1,1,1),(1,1,3),(2,0,2)] := by decide +kernel
private theorem rhombicLine11 : RowTest (directions .rhombic) rhombicF rhombicW (2,2,0)
    [(0,0,0),(0,2,0),(-1,1,1),(1,1,-1),(0,2,0),(0,0,0),(2,2,0),(0,2,2),(2,2,0),(1,1,-1),(1,1,1),(2,2,0),(1,3,1),(2,2,0)] := by decide +kernel
private theorem rhombicLine12 : RowTest (directions .rhombic) rhombicF rhombicW (2,2,2)
    [(0,0,2),(-1,1,1),(0,2,2),(0,2,2),(1,1,3),(0,0,2),(0,2,0),(2,2,2),(2,2,2),(1,1,1),(1,1,3),(1,3,1),(2,2,2),(2,2,2)] := by decide +kernel
private theorem rhombicLine13 : RowTest (directions .rhombic) rhombicF rhombicW (3,1,1)
    [(0,0,0),(1,-1,1),(1,-1,1),(1,1,-1),(1,1,1),(2,0,0),(2,0,0),(2,0,2),(2,2,0),(3,1,1),(3,1,1),(3,1,1),(3,1,1),(3,1,1)] := by decide +kernel

private theorem rhombicProof : IncidenceCheck (directions .rhombic) rhombicW rhombicF := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · let row := fun a => ∀ b ∈ rhombicW, CheckedPair (directions .rhombic) rhombicF a b
    change ∀ a ∈ rhombicW, row a
    simp only [rhombicW,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨rhombicLine0.sound,rhombicLine1.sound,rhombicLine2.sound,rhombicLine3.sound,rhombicLine4.sound,rhombicLine5.sound,rhombicLine6.sound,rhombicLine7.sound,rhombicLine8.sound,rhombicLine9.sound,rhombicLine10.sound,rhombicLine11.sound,rhombicLine12.sound,rhombicLine13.sound⟩

private def elongatedW : List V := [(-1,1,1),
  (-1,1,2),
  (0,0,0),
  (0,0,3),
  (0,2,0),
  (0,2,3),
  (1,-1,1),
  (1,-1,2),
  (1,1,-1),
  (1,1,4),
  (1,3,1),
  (1,3,2),
  (2,0,0),
  (2,0,3),
  (2,2,0),
  (2,2,3),
  (3,1,1),
  (3,1,2)]

private def elongatedF : List Cap :=
  [⟨(-1,-1,0),0,(-1,1,1),(-1,1,2),(0,0,0)⟩,
  ⟨(-1,0,-1),0,(-1,1,1),(0,0,0),(0,2,0)⟩,
  ⟨(-1,0,1),3,(-1,1,2),(0,0,3),(0,2,3)⟩,
  ⟨(-1,1,0),2,(-1,1,1),(-1,1,2),(0,2,0)⟩,
  ⟨(0,-1,-1),0,(0,0,0),(1,-1,1),(1,1,-1)⟩,
  ⟨(0,-1,1),3,(0,0,3),(1,-1,2),(1,1,4)⟩,
  ⟨(0,1,-1),2,(0,2,0),(1,1,-1),(1,3,1)⟩,
  ⟨(0,1,1),5,(0,2,3),(1,1,4),(1,3,2)⟩,
  ⟨(1,-1,0),2,(1,-1,1),(1,-1,2),(2,0,0)⟩,
  ⟨(1,0,-1),2,(1,1,-1),(2,0,0),(2,2,0)⟩,
  ⟨(1,0,1),5,(1,1,4),(2,0,3),(2,2,3)⟩,
  ⟨(1,1,0),4,(1,3,1),(1,3,2),(2,2,0)⟩]

private theorem elongatedLine0 : RowTest (directions .elongated) elongatedF elongatedW (-1,1,1)
    [(-1,1,1),(-1,1,1),(-1,1,1),(-1,1,2),(-1,1,1),(-1,1,2),(0,0,0),(-1,1,2),(0,0,0),(-1,1,2),(0,2,0),(-1,1,2),(0,0,0),(-1,1,2),(0,0,0),(-1,1,2),(0,0,0),(-1,1,2)] := by decide +kernel
private theorem elongatedLine1 : RowTest (directions .elongated) elongatedF elongatedW (-1,1,2)
    [(-1,1,2),(-1,1,2),(-1,1,1),(-1,1,2),(-1,1,1),(-1,1,2),(-1,1,1),(0,0,1),(-1,1,1),(0,0,3),(-1,1,1),(0,2,1),(-1,1,1),(0,0,1),(-1,1,1),(0,0,3),(-1,1,1),(0,0,1)] := by decide +kernel
private theorem elongatedLine2 : RowTest (directions .elongated) elongatedF elongatedW (0,0,0)
    [(0,0,0),(-1,1,1),(0,0,0),(-1,1,1),(-1,1,1),(-1,1,1),(0,0,0),(0,0,1),(0,0,0),(-1,1,1),(-1,1,1),(-1,1,1),(1,-1,1),(0,0,1),(0,2,0),(-1,1,1),(1,-1,1),(0,0,1)] := by decide +kernel
private theorem elongatedLine3 : RowTest (directions .elongated) elongatedF elongatedW (0,0,3)
    [(-1,1,2),(0,0,3),(-1,1,1),(0,0,3),(-1,1,1),(-1,1,2),(0,0,2),(0,0,3),(-1,1,1),(0,0,3),(-1,1,1),(-1,1,2),(0,0,0),(1,-1,2),(-1,1,1),(0,2,3),(0,0,2),(1,-1,2)] := by decide +kernel
private theorem elongatedLine4 : RowTest (directions .elongated) elongatedF elongatedW (0,2,0)
    [(0,2,0),(-1,1,1),(-1,1,1),(-1,1,1),(0,2,0),(-1,1,1),(-1,1,1),(-1,1,1),(0,2,0),(-1,1,1),(0,2,0),(0,2,1),(0,0,0),(-1,1,1),(1,1,-1),(0,2,1),(1,1,-1),(0,2,1)] := by decide +kernel
private theorem elongatedLine5 : RowTest (directions .elongated) elongatedF elongatedW (0,2,3)
    [(-1,1,2),(0,2,3),(-1,1,1),(-1,1,2),(-1,1,1),(0,2,3),(-1,1,1),(-1,1,2),(-1,1,1),(0,2,3),(0,2,2),(0,2,3),(-1,1,1),(0,0,3),(0,2,0),(1,1,4),(0,2,2),(1,1,2)] := by decide +kernel
private theorem elongatedLine6 : RowTest (directions .elongated) elongatedF elongatedW (1,-1,1)
    [(0,0,0),(-1,1,1),(1,-1,1),(0,0,2),(-1,1,1),(-1,1,1),(1,-1,1),(1,-1,1),(0,0,0),(0,0,2),(-1,1,1),(-1,1,1),(1,-1,1),(1,-1,2),(0,0,0),(0,0,2),(2,0,0),(1,-1,2)] := by decide +kernel
private theorem elongatedLine7 : RowTest (directions .elongated) elongatedF elongatedW (1,-1,2)
    [(-1,1,2),(0,0,1),(0,0,1),(1,-1,2),(-1,1,1),(-1,1,2),(1,-1,2),(1,-1,2),(0,0,0),(0,0,3),(-1,1,1),(-1,1,2),(1,-1,1),(1,-1,2),(0,0,0),(0,0,3),(1,-1,1),(2,0,1)] := by decide +kernel
private theorem elongatedLine8 : RowTest (directions .elongated) elongatedF elongatedW (1,1,-1)
    [(0,0,0),(-1,1,1),(1,1,-1),(-1,1,1),(1,1,-1),(-1,1,1),(0,0,0),(0,0,0),(1,1,-1),(-1,1,1),(0,2,0),(0,2,0),(1,1,-1),(0,0,0),(1,1,-1),(0,2,0),(2,0,0),(1,1,0)] := by decide +kernel
private theorem elongatedLine9 : RowTest (directions .elongated) elongatedF elongatedW (1,1,4)
    [(-1,1,2),(0,0,3),(-1,1,1),(1,1,4),(-1,1,1),(1,1,4),(0,0,2),(0,0,3),(-1,1,1),(1,1,4),(0,2,2),(0,2,3),(0,0,2),(1,1,4),(0,2,2),(1,1,4),(1,1,3),(2,0,3)] := by decide +kernel
private theorem elongatedLine10 : RowTest (directions .elongated) elongatedF elongatedW (1,3,1)
    [(0,2,0),(-1,1,1),(-1,1,1),(-1,1,1),(1,3,1),(0,2,2),(-1,1,1),(-1,1,1),(0,2,0),(0,2,2),(1,3,1),(1,3,1),(0,2,0),(0,2,2),(1,3,1),(1,3,2),(2,2,0),(1,3,2)] := by decide +kernel
private theorem elongatedLine11 : RowTest (directions .elongated) elongatedF elongatedW (1,3,2)
    [(-1,1,2),(0,2,1),(-1,1,1),(-1,1,2),(0,2,1),(1,3,2),(-1,1,1),(-1,1,2),(0,2,0),(0,2,3),(1,3,2),(1,3,2),(0,2,0),(0,2,3),(1,3,1),(1,3,2),(1,3,1),(2,2,1)] := by decide +kernel
private theorem elongatedLine12 : RowTest (directions .elongated) elongatedF elongatedW (2,0,0)
    [(0,0,0),(-1,1,1),(1,-1,1),(0,0,0),(0,0,0),(-1,1,1),(2,0,0),(1,-1,1),(2,0,0),(0,0,2),(0,2,0),(0,2,0),(2,0,0),(1,-1,1),(1,1,-1),(1,1,1),(2,0,0),(2,0,1)] := by decide +kernel
private theorem elongatedLine13 : RowTest (directions .elongated) elongatedF elongatedW (2,0,3)
    [(-1,1,2),(0,0,1),(0,0,1),(1,-1,2),(-1,1,1),(0,0,3),(1,-1,2),(2,0,3),(0,0,0),(2,0,3),(0,2,2),(0,2,3),(1,-1,1),(2,0,3),(1,1,1),(1,1,4),(2,0,2),(2,0,3)] := by decide +kernel
private theorem elongatedLine14 : RowTest (directions .elongated) elongatedF elongatedW (2,2,0)
    [(0,0,0),(-1,1,1),(0,2,0),(-1,1,1),(1,1,-1),(0,2,0),(0,0,0),(0,0,0),(2,2,0),(0,2,2),(2,2,0),(1,3,1),(1,1,-1),(1,1,1),(2,2,0),(1,3,1),(2,2,0),(2,2,1)] := by decide +kernel
private theorem elongatedLine15 : RowTest (directions .elongated) elongatedF elongatedW (2,2,3)
    [(-1,1,2),(0,0,3),(-1,1,1),(0,2,3),(0,2,1),(1,1,4),(0,0,2),(0,0,3),(0,2,0),(2,2,3),(1,3,2),(2,2,3),(1,1,1),(1,1,4),(1,3,1),(2,2,3),(2,2,2),(2,2,3)] := by decide +kernel
private theorem elongatedLine16 : RowTest (directions .elongated) elongatedF elongatedW (3,1,1)
    [(0,0,0),(-1,1,1),(1,-1,1),(0,0,2),(1,1,-1),(0,2,2),(2,0,0),(1,-1,1),(2,0,0),(1,1,3),(2,2,0),(1,3,1),(3,1,1),(2,0,2),(3,1,1),(2,2,2),(3,1,1),(3,1,1)] := by decide +kernel
private theorem elongatedLine17 : RowTest (directions .elongated) elongatedF elongatedW (3,1,2)
    [(-1,1,2),(0,0,1),(0,0,1),(1,-1,2),(0,2,1),(1,1,2),(1,-1,2),(2,0,1),(1,1,0),(2,0,3),(1,3,2),(2,2,1),(2,0,1),(3,1,2),(2,2,1),(3,1,2),(3,1,2),(3,1,2)] := by decide +kernel

private theorem elongatedProof : IncidenceCheck (directions .elongated) elongatedW elongatedF := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · let row := fun a => ∀ b ∈ elongatedW, CheckedPair (directions .elongated) elongatedF a b
    change ∀ a ∈ elongatedW, row a
    simp only [elongatedW,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨elongatedLine0.sound,elongatedLine1.sound,elongatedLine2.sound,elongatedLine3.sound,elongatedLine4.sound,elongatedLine5.sound,elongatedLine6.sound,elongatedLine7.sound,elongatedLine8.sound,elongatedLine9.sound,elongatedLine10.sound,elongatedLine11.sound,elongatedLine12.sound,elongatedLine13.sound,elongatedLine14.sound,elongatedLine15.sound,elongatedLine16.sound,elongatedLine17.sound⟩

private def truncatedW : List V := [(0,0,0),
  (0,1,-1),
  (0,1,1),
  (0,2,0),
  (1,-1,0),
  (1,1,-2),
  (1,1,2),
  (1,3,0),
  (2,-1,-1),
  (2,-1,1),
  (2,0,-2),
  (2,0,2),
  (2,2,-2),
  (2,2,2),
  (2,3,-1),
  (2,3,1),
  (3,-1,0),
  (3,1,-2),
  (3,1,2),
  (3,3,0),
  (4,0,0),
  (4,1,-1),
  (4,1,1),
  (4,2,0)]

private def truncatedF : List Cap :=
  [⟨(-1,-1,-1),0,(0,0,0),(0,1,-1),(1,-1,0)⟩,
  ⟨(-1,-1,1),0,(0,0,0),(0,1,1),(1,-1,0)⟩,
  ⟨(-1,0,0),0,(0,0,0),(0,1,-1),(0,1,1)⟩,
  ⟨(-1,1,-1),2,(0,1,-1),(0,2,0),(1,1,-2)⟩,
  ⟨(-1,1,1),2,(0,1,1),(0,2,0),(1,1,2)⟩,
  ⟨(0,-1,0),1,(1,-1,0),(2,-1,-1),(2,-1,1)⟩,
  ⟨(0,0,-1),2,(1,1,-2),(2,0,-2),(2,2,-2)⟩,
  ⟨(0,0,1),2,(1,1,2),(2,0,2),(2,2,2)⟩,
  ⟨(0,1,0),3,(1,3,0),(2,3,-1),(2,3,1)⟩,
  ⟨(1,-1,-1),4,(2,-1,-1),(2,0,-2),(3,-1,0)⟩,
  ⟨(1,-1,1),4,(2,-1,1),(2,0,2),(3,-1,0)⟩,
  ⟨(1,0,0),4,(4,0,0),(4,1,-1),(4,1,1)⟩,
  ⟨(1,1,-1),6,(2,2,-2),(2,3,-1),(3,1,-2)⟩,
  ⟨(1,1,1),6,(2,2,2),(2,3,1),(3,1,2)⟩]

private theorem truncatedLine0 : RowTest (directions .truncated) truncatedF truncatedW (0,0,0)
    [(0,0,0),(0,0,0),(0,0,0),(0,1,-1),(0,0,0),(0,1,-1),(0,1,1),(0,1,-1),(1,-1,0),(1,-1,0),(0,1,-1),(0,1,1),(0,1,-1),(0,1,1),(0,1,-1),(0,1,-1),(1,-1,0),(0,1,-1),(0,1,1),(0,1,-1),(1,-1,0),(0,1,-1),(0,1,1),(0,1,-1)] := by decide +kernel
private theorem truncatedLine1 : RowTest (directions .truncated) truncatedF truncatedW (0,1,-1)
    [(0,1,-1),(0,1,-1),(0,0,0),(0,1,-1),(0,0,0),(0,1,-1),(0,0,0),(0,2,0),(0,0,0),(0,0,0),(1,0,-1),(0,0,0),(1,1,-2),(0,0,0),(0,2,0),(0,1,1),(0,0,0),(1,0,-1),(0,0,0),(0,2,0),(0,0,0),(1,0,-1),(0,0,0),(0,2,0)] := by decide +kernel
private theorem truncatedLine2 : RowTest (directions .truncated) truncatedF truncatedW (0,1,1)
    [(0,1,1),(0,0,0),(0,1,1),(0,1,1),(0,0,0),(0,0,0),(0,1,1),(0,2,0),(0,0,0),(0,0,0),(0,0,0),(1,0,1),(0,0,0),(1,1,2),(0,1,-1),(0,2,0),(0,0,0),(0,0,0),(1,0,1),(0,2,0),(0,0,0),(0,0,0),(1,0,1),(0,2,0)] := by decide +kernel
private theorem truncatedLine3 : RowTest (directions .truncated) truncatedF truncatedW (0,2,0)
    [(0,1,-1),(0,2,0),(0,2,0),(0,2,0),(0,0,0),(0,1,-1),(0,1,1),(0,2,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,1,-1),(0,1,1),(1,2,-1),(1,2,1),(0,0,0),(0,1,-1),(0,1,1),(1,2,-1),(0,0,0),(0,1,-1),(0,1,1),(1,1,0)] := by decide +kernel
private theorem truncatedLine4 : RowTest (directions .truncated) truncatedF truncatedW (1,-1,0)
    [(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(1,-1,0),(1,-1,0),(1,0,-1),(1,0,1),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,-1,-1),(1,0,-1),(1,0,1),(0,0,0),(2,-1,-1),(1,0,-1),(1,0,1),(1,0,-1)] := by decide +kernel
private theorem truncatedLine5 : RowTest (directions .truncated) truncatedF truncatedW (1,1,-2)
    [(0,1,-1),(1,1,-2),(0,0,0),(0,1,-1),(0,0,0),(1,1,-2),(0,0,0),(0,1,-1),(1,0,-1),(0,0,0),(1,1,-2),(0,0,0),(1,1,-2),(0,0,0),(1,2,-1),(0,1,-1),(1,-1,0),(2,0,-2),(0,0,0),(1,2,-1),(1,0,-1),(2,0,-2),(1,0,-1),(1,2,-1)] := by decide +kernel
private theorem truncatedLine6 : RowTest (directions .truncated) truncatedF truncatedW (1,1,2)
    [(0,1,1),(0,0,0),(1,1,2),(0,1,1),(0,0,0),(0,0,0),(1,1,2),(0,1,1),(0,0,0),(1,0,1),(0,0,0),(1,1,2),(0,0,0),(1,1,2),(0,1,1),(1,2,1),(1,-1,0),(0,0,0),(2,0,2),(1,2,1),(1,0,1),(1,0,1),(2,0,2),(1,2,1)] := by decide +kernel
private theorem truncatedLine7 : RowTest (directions .truncated) truncatedF truncatedW (1,3,0)
    [(0,1,-1),(0,2,0),(0,2,0),(1,3,0),(0,0,0),(0,1,-1),(0,1,1),(1,3,0),(0,0,0),(0,0,0),(0,1,-1),(0,1,1),(1,2,-1),(1,2,1),(1,3,0),(1,3,0),(0,0,0),(1,1,-2),(1,1,2),(2,3,-1),(1,1,0),(1,2,-1),(1,2,1),(2,2,0)] := by decide +kernel
private theorem truncatedLine8 : RowTest (directions .truncated) truncatedF truncatedW (2,-1,-1)
    [(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(2,-1,-1),(1,0,-1),(0,0,0),(0,0,0),(2,-1,-1),(1,-1,0),(2,-1,-1),(1,-1,0),(1,0,-1),(0,0,0),(0,1,-1),(0,0,0),(2,-1,-1),(2,0,-2),(1,-1,0),(1,0,-1),(3,-1,0),(2,0,-2),(2,-1,1),(2,0,-2)] := by decide +kernel
private theorem truncatedLine9 : RowTest (directions .truncated) truncatedF truncatedW (2,-1,1)
    [(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(2,-1,1),(0,0,0),(1,0,1),(0,0,0),(1,-1,0),(2,-1,1),(1,-1,0),(2,-1,1),(0,0,0),(1,0,1),(0,0,0),(0,1,1),(2,-1,1),(1,-1,0),(2,0,2),(1,0,1),(3,-1,0),(2,-1,-1),(2,0,2),(2,0,0)] := by decide +kernel
private theorem truncatedLine10 : RowTest (directions .truncated) truncatedF truncatedW (2,0,-2)
    [(0,1,-1),(1,0,-1),(0,0,0),(0,0,0),(1,0,-1),(2,0,-2),(0,0,0),(0,1,-1),(2,0,-2),(1,-1,0),(2,0,-2),(0,0,0),(1,1,-2),(0,0,0),(1,1,-2),(0,1,-1),(2,-1,-1),(2,0,-2),(1,-1,0),(1,1,-2),(2,-1,-1),(3,0,-1),(2,-1,-1),(2,1,-1)] := by decide +kernel
private theorem truncatedLine11 : RowTest (directions .truncated) truncatedF truncatedW (2,0,2)
    [(0,1,1),(0,0,0),(1,0,1),(0,0,0),(1,0,1),(0,0,0),(2,0,2),(0,1,1),(1,-1,0),(2,0,2),(0,0,0),(2,0,2),(0,0,0),(1,1,2),(0,1,1),(1,1,2),(2,-1,1),(1,-1,0),(2,0,2),(1,1,2),(2,-1,1),(2,-1,1),(3,0,1),(2,1,1)] := by decide +kernel
private theorem truncatedLine12 : RowTest (directions .truncated) truncatedF truncatedW (2,2,-2)
    [(0,1,-1),(1,1,-2),(0,0,0),(0,1,-1),(0,0,0),(2,2,-2),(0,0,0),(1,2,-1),(1,0,-1),(0,0,0),(1,1,-2),(0,0,0),(2,2,-2),(0,2,0),(2,2,-2),(1,2,-1),(1,0,-1),(2,2,-2),(1,1,0),(2,3,-1),(2,0,-2),(3,1,-2),(2,1,-1),(2,3,-1)] := by decide +kernel
private theorem truncatedLine13 : RowTest (directions .truncated) truncatedF truncatedW (2,2,2)
    [(0,1,1),(0,0,0),(1,1,2),(0,1,1),(0,0,0),(0,0,0),(2,2,2),(1,2,1),(0,0,0),(1,0,1),(0,0,0),(1,1,2),(0,2,0),(2,2,2),(1,2,1),(2,2,2),(1,0,1),(1,1,0),(2,2,2),(2,3,1),(2,0,2),(2,1,1),(3,1,2),(2,3,1)] := by decide +kernel
private theorem truncatedLine14 : RowTest (directions .truncated) truncatedF truncatedW (2,3,-1)
    [(0,1,-1),(0,2,0),(0,1,-1),(1,2,-1),(0,0,0),(1,2,-1),(0,1,1),(2,3,-1),(0,1,-1),(0,0,0),(1,1,-2),(0,1,1),(2,3,-1),(1,2,1),(2,3,-1),(1,3,0),(1,0,-1),(2,2,-2),(1,2,1),(2,3,-1),(2,1,-1),(2,2,-2),(2,2,0),(3,2,-1)] := by decide +kernel
private theorem truncatedLine15 : RowTest (directions .truncated) truncatedF truncatedW (2,3,1)
    [(0,1,-1),(0,1,1),(0,2,0),(1,2,1),(0,0,0),(0,1,-1),(1,2,1),(2,3,1),(0,0,0),(0,1,1),(0,1,-1),(1,1,2),(1,2,-1),(2,3,1),(1,3,0),(2,3,1),(1,0,1),(1,2,-1),(2,2,2),(2,3,1),(2,1,1),(2,2,0),(2,2,2),(3,2,1)] := by decide +kernel
private theorem truncatedLine16 : RowTest (directions .truncated) truncatedF truncatedW (3,-1,0)
    [(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(2,-1,-1),(1,-1,0),(1,-1,0),(0,0,0),(3,-1,0),(3,-1,0),(2,-1,-1),(2,-1,1),(1,0,-1),(1,0,1),(1,0,-1),(1,0,1),(3,-1,0),(2,-1,-1),(2,-1,1),(2,0,0),(3,-1,0),(3,0,-1),(3,0,1),(3,0,-1)] := by decide +kernel
private theorem truncatedLine17 : RowTest (directions .truncated) truncatedF truncatedW (3,1,-2)
    [(0,1,-1),(1,0,-1),(0,0,0),(0,1,-1),(1,0,-1),(2,0,-2),(0,0,0),(1,1,-2),(2,0,-2),(1,-1,0),(3,1,-2),(1,-1,0),(3,1,-2),(1,1,0),(2,2,-2),(1,2,-1),(2,-1,-1),(3,1,-2),(2,0,0),(2,2,-2),(3,0,-1),(3,1,-2),(3,0,-1),(3,2,-1)] := by decide +kernel
private theorem truncatedLine18 : RowTest (directions .truncated) truncatedF truncatedW (3,1,2)
    [(0,1,1),(0,0,0),(1,0,1),(0,1,1),(1,0,1),(0,0,0),(2,0,2),(1,1,2),(1,-1,0),(2,0,2),(1,-1,0),(3,1,2),(1,1,0),(3,1,2),(1,2,1),(2,2,2),(2,-1,1),(2,0,0),(3,1,2),(2,2,2),(3,0,1),(3,0,1),(3,1,2),(3,2,1)] := by decide +kernel
private theorem truncatedLine19 : RowTest (directions .truncated) truncatedF truncatedW (3,3,0)
    [(0,1,-1),(0,2,0),(0,2,0),(1,2,-1),(0,0,0),(1,2,-1),(1,2,1),(2,3,-1),(1,0,-1),(1,0,1),(1,1,-2),(1,1,2),(2,3,-1),(2,3,1),(3,3,0),(3,3,0),(2,0,0),(2,2,-2),(2,2,2),(3,3,0),(3,1,0),(3,2,-1),(3,2,1),(3,3,0)] := by decide +kernel
private theorem truncatedLine20 : RowTest (directions .truncated) truncatedF truncatedW (4,0,0)
    [(1,-1,0),(0,0,0),(0,0,0),(0,0,0),(2,-1,-1),(1,0,-1),(1,0,1),(1,1,0),(3,-1,0),(3,-1,0),(2,-1,-1),(2,-1,1),(2,0,-2),(2,0,2),(2,1,-1),(2,1,1),(4,0,0),(3,0,-1),(3,0,1),(3,1,0),(4,0,0),(4,0,0),(4,0,0),(4,1,-1)] := by decide +kernel
private theorem truncatedLine21 : RowTest (directions .truncated) truncatedF truncatedW (4,1,-1)
    [(0,1,-1),(1,0,-1),(0,0,0),(0,1,-1),(1,0,-1),(2,0,-2),(1,0,1),(1,2,-1),(2,0,-2),(2,-1,-1),(3,0,-1),(2,-1,1),(3,1,-2),(2,1,1),(2,2,-2),(2,2,0),(3,0,-1),(4,1,-1),(3,0,1),(3,2,-1),(4,1,-1),(4,1,-1),(4,0,0),(4,1,-1)] := by decide +kernel
private theorem truncatedLine22 : RowTest (directions .truncated) truncatedF truncatedW (4,1,1)
    [(0,1,1),(0,0,0),(1,0,1),(0,1,1),(1,0,1),(1,0,-1),(2,0,2),(1,2,1),(2,-1,1),(2,0,2),(2,-1,-1),(3,0,1),(2,1,-1),(3,1,2),(2,2,0),(2,2,2),(3,0,1),(3,0,-1),(4,1,1),(3,2,1),(4,1,1),(4,0,0),(4,1,1),(4,1,1)] := by decide +kernel
private theorem truncatedLine23 : RowTest (directions .truncated) truncatedF truncatedW (4,2,0)
    [(0,1,-1),(0,2,0),(0,2,0),(1,1,0),(1,0,-1),(1,2,-1),(1,2,1),(2,2,0),(2,0,-2),(2,0,0),(2,1,-1),(2,1,1),(2,3,-1),(2,3,1),(3,2,-1),(3,2,1),(3,0,-1),(3,2,-1),(3,2,1),(4,2,0),(4,1,-1),(4,2,0),(4,2,0),(4,2,0)] := by decide +kernel

private theorem truncatedProof : IncidenceCheck (directions .truncated) truncatedW truncatedF := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · let row := fun a => ∀ b ∈ truncatedW, CheckedPair (directions .truncated) truncatedF a b
    change ∀ a ∈ truncatedW, row a
    simp only [truncatedW,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨truncatedLine0.sound,truncatedLine1.sound,truncatedLine2.sound,truncatedLine3.sound,truncatedLine4.sound,truncatedLine5.sound,truncatedLine6.sound,truncatedLine7.sound,truncatedLine8.sound,truncatedLine9.sound,truncatedLine10.sound,truncatedLine11.sound,truncatedLine12.sound,truncatedLine13.sound,truncatedLine14.sound,truncatedLine15.sound,truncatedLine16.sound,truncatedLine17.sound,truncatedLine18.sound,truncatedLine19.sound,truncatedLine20.sound,truncatedLine21.sound,truncatedLine22.sound,truncatedLine23.sound⟩

theorem model_incidence (k : Kind) : Incidence (poly k) := by
  cases k
  · exact boxProof.sound
  · exact prismProof.sound
  · exact rhombicProof.sound
  · exact elongatedProof.sound
  · exact truncatedProof.sound

end Fedorov
