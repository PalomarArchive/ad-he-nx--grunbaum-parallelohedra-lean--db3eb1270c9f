module

public import Fedorov.Panels

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Semi
open Set Topology

def lower (c : Cell) : Triple := ⟨c.vert v0,c.vert v1,c.vert v2⟩

theorem lower_sub (c : Cell) : (lower c).bag ⊆ c.bag := by
  intro v hv
  simp only [lower,Triple.bag,Cell.bag,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
  tauto

theorem lower_size (c : Cell) : (lower c).bag.card = 3 := by
  simp [lower,Triple.bag,c.inj.eq_iff,v0,v1,v2]

theorem lower_area {c : Cell} {x} :
    x ∈ region (lower c).bag ↔
      ∃ a b : ℝ, a ≤ 1 ∧ b ≤ a ∧ 0 ≤ b ∧ x = c.loc (a,b,0) := by
  constructor
  · intro hx
    have hu := region_mono (lower_sub c) hx
    obtain ⟨hw,he⟩ := reconstruct hu
    have hd := hx (c.vert v3) (by simp [lower,Triple.bag,c.inj.eq_iff,v0,v1,v2,v3])
    have hm := hw.one
    rw [c.sum] at hm
    rw [bary,c.sum,c.mix _ _ _ _ hm,hd,add_zero] at he
    exact ⟨_,_,by linarith [hw.nn (c.vert v0)],by linarith [hw.nn (c.vert v1)],hw.nn _,he.symm⟩
  · rintro ⟨a,b,ha,hb,hb',rfl⟩
    intro v hv
    simp only [lower,Triple.bag,Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    rw [c.hats ha hb hb' le_rfl]
    simp [hv.1,hv.2.1,hv.2.2]

def flip : Order → Order
  | .xyz => .yxz
  | .yxz => .xyz
  | .yzx => .zyx
  | .zyx => .yzx
  | .zxy => .xzy
  | .xzy => .zxy

theorem flip_run (o : Order) (a b : ℝ) : (flip o).run (a,b,0) = o.run (b,a,0) := by
  cases o <;> rfl

def half (s : Panel) (b : Bool) : Triple :=
  lower ⟨s.p,if b then flip s.o else s.o⟩

theorem halves {s : Panel} (hw : s.w = 1) (hh : s.h = 1) {x} :
    x ∈ s.area ↔ ∃ b, x ∈ region (half s b).bag := by
  rw [Panel.area_iff,hw,hh,Nat.cast_one]
  constructor
  · rintro ⟨a,b,ha,ha',hb,hb',he⟩
    rcases le_total b a with h|h
    · exact ⟨false,lower_area.mpr ⟨a,b,ha',h,hb,he⟩⟩
    · refine ⟨true,lower_area.mpr ⟨b,a,hb',h,ha,?_⟩⟩
      change x = pt s.p + (flip s.o).run (b,a,0)
      rw [flip_run,he]
  · rintro ⟨b,hb⟩
    obtain ⟨a,c,a₁,ca,c₀,he⟩ := lower_area.mp hb
    cases b
    · exact ⟨a,c,c₀.trans ca,a₁,c₀,ca.trans a₁,he⟩
    · refine ⟨c,a,c₀,ca.trans a₁,c₀.trans ca,a₁,?_⟩
      rw [← flip_run]; exact he

abbrev TileIx := Fin 4 × Fin 4 × Bool
def fine (s : Panel) (i : TileIx) := half (s.part 1 i.1.val i.2.1.val) i.2.2

theorem fine_reg (s i) : Regular (fine s i).bag := Cell.reg _ |>.sub (lower_sub _)

theorem fine_size (s i) : (fine s i).bag.card = 3 := lower_size _

theorem fine_area {s : Panel} (hw : s.w = 4) (hh : s.h = 4) {x} :
    x ∈ s.area ↔ ∃ i, x ∈ region (fine s i).bag := by
  have div : s.divides 1 := by simp [Panel.divides,hw,hh]
  rw [cut (by decide : 0 < 1) div]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨i,hi,hij⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hij
    simp [hw,hh] at hi hj
    obtain ⟨b,hb⟩ := (halves rfl rfl).mp hx
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩,b),hb⟩
  · rintro ⟨⟨i,j,b⟩,hb⟩
    refine ⟨s.part 1 i j,?_,(halves rfl rfl).mpr ⟨b,hb⟩⟩
    exact List.mem_flatMap.mpr ⟨i.val,by simp [hw],List.mem_map.mpr ⟨j.val,by simp [hh],rfl⟩⟩

end Fedorov.Semi
