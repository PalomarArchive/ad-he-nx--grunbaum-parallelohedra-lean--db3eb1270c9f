module

public import Fedorov.Pairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Section 1.1. A patch translation induces an actual bijection of its
constituent faces. Consequently a paired surface has even face count. -/
noncomputable section
namespace Fedorov
open Set Topology

variable {ι J : Type} [Fintype ι] {S : Set P} {A H : ι → Set P}

theorem patch_onto (atlas : Atlas Finset.univ A H S) {color : Set P → J × Bool}
    {k l} (sep : k ≠ l) {u : P} (tr : (fun x => u+x) '' part S color k = part S color l)
    {i} (ci : color (A i) = k) :
    ∃ j, color (A j) = l ∧ (fun x => u+x) '' A i = A j := by
  obtain ⟨n,d,hn,eq⟩ := (atlas.flat i (Finset.mem_univ _)).plane
  obtain ⟨j,_,cj,ej,sj⟩ := patch_containment atlas sep tr ci hn eq
  obtain ⟨r,_,_,er,sr⟩ := patch_containment atlas sep.symm (pair_inverse tr) cj hn ej.symm
  have ei : H r = H i := by
    rw [← er,eq,show lin n (-u) = -lin n u by simp [lin]; ring,add_neg_cancel_right]
  have ri := atlas.distinct _ (Finset.mem_univ _) _ (Finset.mem_univ _) ei
  subst r
  refine ⟨j,cj,Subset.antisymm sj ?_⟩
  intro x hx
  exact ⟨-u+x,sr ⟨x,hx,rfl⟩,by simp⟩

namespace Pairing

theorem finite (p : Pairing S J) (atlas : Atlas Finset.univ A H S) : Finite J := by
  apply Finite.of_surjective (fun i => (p.color (A i)).1)
  intro j
  obtain ⟨x,F,hF,c,_⟩ := (p.connected (j,false)).nonempty
  rw [atlas.faces] at hF
  obtain ⟨i,_,rfl⟩ := hF
  exact ⟨i,congrArg Prod.fst c⟩

def flipSide (k : J × Bool) : J × Bool := (k.1,!k.2)
def vector (p : Pairing S J) (k : J × Bool) : P :=
  if k.2 then -p.delta k.1 else p.delta k.1

theorem swapped (p : Pairing S J) (k : J × Bool) :
    (fun x => p.vector k + x) '' part S p.color k = part S p.color (flipSide k) := by
  rcases k with ⟨j,b⟩
  cases b
  · exact p.paired j
  · exact pair_inverse (p.paired j)

theorem mates (p : Pairing S J) (atlas : Atlas Finset.univ A H S) :
    ∃ m : ι → ι, Function.Involutive m ∧
      ∀ i, p.color (A (m i)) = flipSide (p.color (A i)) ∧
        (fun x => p.vector (p.color (A i)) + x) '' A i = A (m i) := by
  have sep (k : J × Bool) : k ≠ flipSide k := by
    rcases k with ⟨j,b⟩; cases b <;> simp [flipSide]
  have vv (k : J × Bool) : p.vector (flipSide k) = -p.vector k := by
    rcases k with ⟨j,b⟩; cases b <;> simp [flipSide,vector]
  choose m hm using fun i => patch_onto atlas (sep _) (p.swapped (p.color (A i))) (i:=i) rfl
  refine ⟨m,?_,hm⟩
  intro i
  apply atlas.inj (Finset.mem_univ _) (Finset.mem_univ _)
  rw [← (hm (m i)).2,(hm i).1,vv]
  exact pair_inverse (hm i).2

theorem even (p : Pairing S J) (atlas : Atlas Finset.univ A H S) :
    Even (Fintype.card ι) := by
  classical
  obtain ⟨m,inv,hm⟩ := p.mates atlas
  let side := fun i => (p.color (A i)).2 = true
  have swap (i) : side (m i) ↔ ¬side i := by
    simp [side,(hm i).1,flipSide]
  let e : {i // side i} ≃ {i // ¬side i} := {
    toFun := fun i => ⟨m i,fun h => (swap _).mp h i.property⟩
    invFun := fun i => ⟨m i,(swap _).mpr i.property⟩
    left_inv := fun i => Subtype.ext (inv _)
    right_inv := fun i => Subtype.ext (inv _) }
  refine ⟨Fintype.card {i // side i},?_⟩
  rw [← Fintype.card_congr (Equiv.sumCompl side),Fintype.card_sum,← Fintype.card_congr e]

end Pairing
end Fedorov
