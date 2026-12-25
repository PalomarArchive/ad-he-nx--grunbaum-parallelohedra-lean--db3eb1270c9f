module

public import Fedorov.IntegerMesh
public import Fedorov.Triangle

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Table 2, reconstructed from the triangular frontier. -/
noncomputable section
namespace Fedorov.Integer
open Set

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Id := Fin 13

structure Record where
  normal : V
  offset : ℤ
  parts : List Bag
  deriving Inhabited

def records : List Record :=
  [⟨(0,0,1), 0, [{(0,0,0),(1,0,0),(1,1,0)}]⟩,
  ⟨(0,0,1), 1, [{(2,1,1),(3,1,1),(3,2,1)}]⟩,
  ⟨(0,1,-1), 0, [{(0,0,0),(1,0,0),(1,1,1)},
    {(1,0,0),(1,1,1),(2,1,1)},
    {(1,1,1),(2,1,1),(2,2,2)},
    {(2,1,1),(2,2,2),(3,2,2)}]⟩,
  ⟨(0,1,-1), 1, [{(2,1,0),(2,2,1),(3,2,1)},
    {(2,1,0),(3,1,0),(3,2,1)},
    {(3,1,0),(3,2,1),(4,2,1)},
    {(3,2,1),(4,2,1),(4,3,2)}]⟩,
  ⟨(0,1,0), 1, [{(2,1,0),(2,1,1),(3,1,1)},
    {(2,1,0),(3,1,0),(3,1,1)}]⟩,
  ⟨(0,1,0), 2, [{(2,2,1),(2,2,2),(3,2,2)},
    {(2,2,1),(3,2,1),(3,2,2)}]⟩,
  ⟨(1,-1,0), 0, [{(0,0,0),(1,1,0),(1,1,1)},
    {(1,1,0),(1,1,1),(2,2,1)},
    {(1,1,1),(2,2,1),(2,2,2)}]⟩,
  ⟨(1,-1,0), 1, [{(2,1,1),(3,2,1),(3,2,2)}]⟩,
  ⟨(1,-1,0), 2, [{(3,1,0),(3,1,1),(4,2,1)},
    {(3,1,1),(4,2,1),(4,2,2)}]⟩,
  ⟨(1,0,-1), 1, [{(1,0,0),(1,1,0),(2,1,1)},
    {(1,1,0),(2,1,1),(2,2,1)}]⟩,
  ⟨(1,0,-1), 2, [{(3,1,1),(3,2,1),(4,2,2)},
    {(3,2,1),(4,2,2),(4,3,2)}]⟩,
  ⟨(1,0,0), 2, [{(2,1,0),(2,1,1),(2,2,1)}]⟩,
  ⟨(1,0,0), 4, [{(4,2,1),(4,2,2),(4,3,2)}]⟩]

def recAt (i : Id) := records[i.val]?.getD default
def parts (i : Id) := (recAt i).parts
def n (i : Id) := (recAt i).normal
def d (i : Id) := (recAt i).offset
def wall (i : Id) := plane (pt (n i)) (d i)
def face (i : Id) := carrier (parts i)

theorem part_sub : ∀ i, ∀ t ∈ parts i, t ∈ surface := by decide +kernel
theorem part_all : ∀ t ∈ surface, ∃ i, t ∈ parts i := by decide +kernel
theorem part_peel : ∀ i, peels (parts i).reverse = true := by decide +kernel
theorem part_nonempty : ∀ i, parts i ≠ [] := by decide +kernel

theorem flat_piece (i : Id) (t : Bag) (ht : t ∈ parts i) :
    Flat (wall i) (region t) := by
  have check : ∀ j, ∀ s ∈ parts j, n j ≠ 0 ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, s = {a,b,c} ∧ dot (n j) a = d j ∧
      dot (n j) b = d j ∧ dot (n j) c = d j ∧ cross (b-a) (c-a) ≠ 0 := by decide +kernel
  obtain ⟨hn,a,_,b,_,c,_,eq,ha,hb,hc,cn⟩ := check i t ht
  rw [hull_eq (regular t (part_sub i t ht)),eq]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
  exact flat_hull3 hn ha hb hc cn

theorem disks (i : Id) : IsDisk (face i) :=
  shell_disk (fun s hs => regular s (part_sub i s hs)) (fun s hs => size s (part_sub i s hs))
    (part_peel i)

theorem flat (i : Id) : Flat (wall i) (face i) := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (part_nonempty i)
  have f := flat_piece i t ht
  refine ⟨f.plane,f.ne.mono (carrier_sub ht),?_,?_⟩
  · rintro x ⟨s,hs,hx⟩; exact (flat_piece i s hs).sub hx
  · rintro x ⟨s,hs,hx⟩
    exact closure_mono (inside_mono (carrier_sub hs)) ((flat_piece i s hs).dense hx)

theorem wall_inj : Function.Injective wall := by
  have diff : ∀ i j : Id, i ≠ j → ∃ t ∈ parts i, ∃ v ∈ t, dot (n j) v ≠ d j := by decide +kernel
  intro i j he
  by_contra hn
  obtain ⟨t,ht,v,hv,hne⟩ := diff i j hn
  have hm := (flat_piece i t ht).sub (vertex_mem hv)
  rw [he] at hm
  change lin (pt (n j)) (pt v) = (d j : ℝ) at hm
  simp [hne] at hm

theorem atlas : Atlas Finset.univ face wall (frontier K) := by
  refine ⟨?_,fun i _ => flat i,fun i _ => closed_carrier _,fun _ _ _ _ e => wall_inj e⟩
  rw [front]
  ext x
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨i,hi⟩ := part_all t ht
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,t,hi,hx⟩
  · intro hx
    obtain ⟨i,_,t,ht,xt⟩ := mem_iUnion₂.mp hx
    exact ⟨t,part_sub i t ht,xt⟩

theorem face_inj : Function.Injective face := by
  intro i j he
  exact wall_inj ((flat i).unique (flat j).plane (he.subset.trans (flat j).sub))

theorem face_set : Faces (frontier K) = Set.range face := by simpa using atlas.faces

theorem face_count : (Faces (frontier K)).ncard = 13 := by
  rw [face_set,Set.ncard_range_of_injective face_inj, Nat.card_eq_fintype_card]
  exact Fintype.card_fin 13

theorem no_grouping : ¬ HasGrouping (Faces (frontier K)) := by
  classical
  rw [face_set]
  let idx := fun s : Bag => if h : s ∈ surface then (part_all s h).choose else 0
  apply obstruction mesh (E:=Homeomorph.refl P)
  refine ⟨fun s => face (idx s),?_⟩
  rintro _ ⟨i,rfl⟩ x ⟨s,hs,hx⟩
  have hm := part_sub i s hs
  have hg : s ∈ parts (idx s) := by
    unfold idx; rw [dif_pos hm]; exact (part_all s hm).choose_spec
  have he := (flat_piece _ _ hg).unique (flat i).plane (flat_piece i s hs).sub
  exact ⟨s,hm,congrArg face (wall_inj he),hx⟩

theorem nonconvex : ¬ Convex ℝ K := by
  intro hc
  have mem (v : V) (h : ∃ t ∈ chain, v ∈ t.bag) : pt v ∈ K := by
    obtain ⟨t,ht,hv⟩ := h
    exact mem_solid.mpr ⟨t,ht,vertex_mem hv⟩
  have hh := hc (mem (0,0,0) (by decide)) (mem (3,1,0) (by decide)) (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ht,hx⟩ := mem_solid.mp hh
  have bad : ∀ s ∈ chain, (1,0,0) ∉ s.bag ∨ (2,1,0) ∉ s.bag := by decide +kernel
  rcases bad t ht with h|h
  · have := hx _ h; norm_num [hat,oscill,pt,max_def,min_def] at this
  · have := hx _ h; norm_num [hat,oscill,pt,max_def,min_def] at this

end Fedorov.Integer
