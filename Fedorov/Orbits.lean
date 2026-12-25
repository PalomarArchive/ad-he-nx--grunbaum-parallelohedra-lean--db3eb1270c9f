module

public import Fedorov.Orientation
public import Fedorov.Proposition1
public import Fedorov.Proposition2

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Supplemental certificate checks. Tetrahedron orbits for the fine lattice
and the exact multiplicities in semicross-classes.csv. -/
noncomputable section
namespace Fedorov

theorem Block.orientation_all (t : Cell) : 0 < signedVolume6 t Block.E :=
  orientation t Block.smallD

namespace Semi

set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

abbrev Code := Fin 18 × Fin 4 × Fin 4 × Fin 4 × Order

def repCell (u : Code) : Cell :=
  ⟨(4*(u.1.val:ℤ)+u.2.1.val,u.2.2.1.val,u.2.2.2.1.val),u.2.2.2.2⟩

def sameOrbit (t : Cell) (u : Code) :=
  t.ord = (repCell u).ord ∧ L (t.base-(repCell u).base)

theorem orbit (t : Cell) : ∃! u, sameOrbit t u := by
  let c := coarse t.base
  let r := res c
  have hr : 0 ≤ r ∧ r < 18 := by unfold r res; omega
  let u : Code := (⟨r.toNat,by omega⟩,⟨(t.base.1%4).toNat,by omega⟩,
    ⟨(t.base.2.1%4).toNat,by omega⟩,⟨(t.base.2.2%4).toNat,by omega⟩,t.ord)
  have hu : sameOrbit t u := by
    refine ⟨rfl,c-(r,0,0),?_,?_⟩
    · simp only [r,res,Prod.fst_sub,Prod.snd_sub]; omega
    · simp only [u,c,coarse,four,repCell,Prod.fst_sub,Prod.snd_sub]
      ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> omega
  refine ⟨u,hu,?_⟩
  suffices ∀ v w, sameOrbit t v → sameOrbit t w → v = w from fun v h => this _ _ h hu
  rintro ⟨v,i,j,k,o⟩ ⟨w,i',j',k',o'⟩ ⟨eo,a,ha,ea⟩ ⟨eo',b,hb,eb⟩
  simp only [repCell,four,res,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub] at eo eo' ha hb ea eb
  have hi : i = i' := Fin.ext (by omega)
  have hj : j = j' := Fin.ext (by omega)
  have hk : k = k' := Fin.ext (by omega)
  have hv : v = w := Fin.ext (by omega)
  rw [hi,hj,hk,hv,← eo,← eo']

theorem grid_orbits : Fintype.card Code = 6912 ∧
    (∀ t, ∃! u, sameOrbit t u) ∧ ∀ t, 0 < signedVolume6 t E := by
  refine ⟨?_,orbit,fun t => orientation t smallD⟩
  simp [Code,show Fintype.card Order = 6 by decide]

/-- Number of unordered triangle pairs by displacement, using coarse units. -/
def classTable : List (V × ℕ) :=
  [((-9,0,1),32),((-8,1,-1),32),((-8,1,1),64),((-7,2,-1),32),((-7,2,1),32),
   ((-6,3,-1),32),((-6,3,1),32),((-5,4,-1),32),((-5,4,1),32),((-4,5,-1),32),
   ((-4,5,1),32),((-3,6,-1),32),((-3,6,1),32),((-2,7,-1),32),((-2,7,1),32),
   ((-1,-1,0),512),((-1,8,-1),64),((-1,8,1),32),((0,-9,1),32),((0,0,-2),32)]

def rowsAt (v : V) := Finset.univ.filter (fun r : Row => delta r = v)
def pairsAt (v : V) := Finset.univ.filter (fun i : Ix => delta i.1 = v)

theorem multiplicity (v : V) : (pairsAt v).card = (rowsAt v).card * 32 := by
  have split : pairsAt v = (rowsAt v) ×ˢ (Finset.univ : Finset TileIx) := by
    ext; simp [pairsAt,rowsAt]
  rw [split,Finset.card_product,Finset.card_univ]
  simp [TileIx]

theorem class_counts :
    (classTable.map Prod.fst).Nodup ∧ (∀ r, delta r ∈ classTable.map Prod.fst) ∧
    (∀ p ∈ classTable, (pairsAt p.1).card = p.2) ∧ (classTable.map Prod.snd).sum = 1184 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  have check : ∀ p ∈ classTable, (rowsAt p.1).card * 32 = p.2 := by decide +kernel
  intro p hp; rw [multiplicity,check _ hp]

end Semi
end Fedorov
