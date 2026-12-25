module

public import Fedorov.Integer
public import Fedorov.Grouping
public import Fedorov.Disk

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Integer
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def bags := chain.map Cell.bag

theorem ball : Ball3 K := by
  apply shell_ball (T:=chain)
  decide +kernel

theorem narrow : Narrow bags := by
  constructor
  · intro s hs
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
    simp
  · decide +kernel

theorem mesh : Mesh bags surface := by
  refine ⟨narrow,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem regular : ∀ s ∈ surface, Regular s := by
  intro s hs
  obtain ⟨b,hb,sub⟩ := mesh.sub s hs
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  exact t.reg.sub sub

end Fedorov.Integer
