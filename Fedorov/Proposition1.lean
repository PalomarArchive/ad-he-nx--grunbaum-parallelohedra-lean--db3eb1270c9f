module

public import Fedorov.BlockMesh
public import Fedorov.Facets

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The 38-face construction of Section 4. -/
noncomputable section
namespace Fedorov
open Set Topology

def RationalTriangle (A : Set P) : Prop :=
  ∃ (m : ℕ) (u v w : V), 0 < m ∧ A = tri ((m:ℝ)⁻¹ • pt u) ((m:ℝ)⁻¹ • pt v) ((m:ℝ)⁻¹ • pt w)

namespace Block

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def noise (v : V) : V :=
  if residue v = 0 then (0,0,0) else if residue v = 1 then (1,2,3) else (5,7,13)

def R (v : V) : V := (1000*v.1,1000*v.2.1,1000*v.2.2) + noise v
def D (v : V) : P := (1000:ℝ)⁻¹ • pt (noise v)

theorem smallD : Small D := by
  intro v
  unfold D noise
  split_ifs <;> norm_num [Prod.norm_def,Real.norm_eq_abs,pt,max_le_iff]

abbrev E := warp smallD

theorem encode (v) : E (pt v) = (1000:ℝ)⁻¹ • pt (R v) := by
  rw [warp_pt]
  ext <;> simp [R,D,pt] <;> ring

theorem periodic : ∀ l, lattice l → ∀ v, D (l+v) = D v := by
  intro l hl v
  have he : residue (l+v) = residue v := by
    simp only [lattice,residue,Prod.fst_add,Prod.snd_add] at hl ⊢
    omega
  simp [D,noise,he]

abbrev Id := Fin 38

def table : List Triple :=
  [⟨(-1,-1,-2),(0,-1,-2),(0,-1,-1)⟩,
  ⟨(-1,-1,-2),(0,-1,-2),(0,0,-1)⟩,
  ⟨(-1,-1,-2),(0,-1,-1),(0,0,-1)⟩,
  ⟨(0,-1,-2),(0,-1,-1),(1,0,-1)⟩,
  ⟨(0,-1,-2),(0,0,-1),(1,0,-1)⟩,
  ⟨(0,-1,-1),(0,0,-1),(0,0,0)⟩,
  ⟨(0,-1,-1),(1,0,-1),(1,0,0)⟩,
  ⟨(0,-1,-1),(1,0,0),(0,0,0)⟩,
  ⟨(0,0,-1),(1,0,-1),(1,0,0)⟩,
  ⟨(0,0,-1),(1,0,0),(1,1,0)⟩,
  ⟨(0,0,-1),(0,0,0),(1,1,0)⟩,
  ⟨(1,0,0),(0,0,0),(1,0,1)⟩,
  ⟨(1,0,0),(1,1,0),(1,1,1)⟩,
  ⟨(1,0,0),(1,1,1),(2,1,1)⟩,
  ⟨(1,0,0),(1,0,1),(2,1,1)⟩,
  ⟨(0,0,0),(1,1,0),(1,1,1)⟩,
  ⟨(0,0,0),(1,1,1),(1,0,1)⟩,
  ⟨(1,1,1),(1,0,1),(1,1,2)⟩,
  ⟨(1,1,1),(2,1,1),(2,1,2)⟩,
  ⟨(1,1,1),(2,1,2),(2,2,2)⟩,
  ⟨(1,1,1),(1,1,2),(2,2,2)⟩,
  ⟨(1,0,1),(2,1,1),(2,1,2)⟩,
  ⟨(1,0,1),(2,1,2),(1,1,2)⟩,
  ⟨(2,1,2),(1,1,2),(2,1,3)⟩,
  ⟨(2,1,2),(2,2,2),(2,2,3)⟩,
  ⟨(2,1,2),(2,2,3),(3,2,3)⟩,
  ⟨(2,1,2),(2,1,3),(3,2,3)⟩,
  ⟨(1,1,2),(2,2,2),(2,2,3)⟩,
  ⟨(1,1,2),(2,2,3),(2,1,3)⟩,
  ⟨(2,2,3),(2,1,3),(2,2,4)⟩,
  ⟨(2,2,3),(3,2,3),(3,2,4)⟩,
  ⟨(2,2,3),(3,2,4),(3,3,4)⟩,
  ⟨(2,2,3),(2,2,4),(3,3,4)⟩,
  ⟨(2,1,3),(3,2,3),(3,2,4)⟩,
  ⟨(2,1,3),(3,2,4),(2,2,4)⟩,
  ⟨(3,2,4),(2,2,4),(3,3,5)⟩,
  ⟨(3,2,4),(3,3,4),(3,3,5)⟩,
  ⟨(2,2,4),(3,3,4),(3,3,5)⟩]

def t (i : Id) := table[i.val]?.getD default
def H (i : Id) := (t i).wall R (1000:ℝ)⁻¹
def A (i : Id) := (t i).image E
def U := E '' K

theorem included : ∀ i, (t i).bag ∈ surface := by decide +kernel
theorem complete : ∀ s ∈ surface, ∃ i, (t i).bag = s := by decide +kernel
theorem ok (i) : Regular (t i).bag := regular _ (included i)
theorem good : ∀ i, (t i).normal R ≠ 0 := by decide +kernel

theorem coverT : frontier K = ⋃ i, region (t i).bag := by
  rw [front]
  ext x
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨i,rfl⟩ := complete s hs
    exact mem_iUnion.mpr ⟨i,hx⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨_,included i,hi⟩

theorem flat (i) : Flat (H i) (A i) :=
  Triple.flat smallD (by norm_num : (1000:ℝ)⁻¹ ≠ 0) encode (ok i) (good i)

theorem distinct : Function.Injective H := by
  have test : ∀ i j : Id, i ≠ j → ∃ v ∈ (t i).bag,
      dot ((t j).normal R) (R v) ≠ dot ((t j).normal R) (R (t j).a) := by decide +kernel
  intro i j he
  by_contra hn
  exact Triple.wall_ne (by norm_num : (1000:ℝ)⁻¹ ≠ 0) (test i j hn) smallD encode (flat i) he

theorem atlas : Atlas Finset.univ A H (frontier U) := by
  refine ⟨?_,fun i _ => flat i,?_,fun _ _ _ _ e => distinct e⟩
  · simp only [U,← Homeomorph.image_frontier,coverT,image_iUnion,Finset.mem_univ,iUnion_true]
    rfl
  · intro i _
    exact ((compact_region (ok i)).image E.continuous).isClosed

theorem Ainj : Function.Injective A := by intro i j he; exact atlas.inj (Finset.mem_univ _) (Finset.mem_univ _) he

theorem faces : Faces (frontier U) = range A := by simpa using atlas.faces

theorem triangles : ∀ F ∈ Faces (frontier U), RationalTriangle F := by
  rw [faces]
  rintro _ ⟨i,rfl⟩
  refine ⟨1000,R (t i).a,R (t i).b,R (t i).c,by decide,?_⟩
  unfold A
  rw [Triple.form smallD (ok i)]
  norm_num [encode]

theorem obstructionU : ¬ HasGrouping (Faces (frontier U)) := by
  apply obstruction mesh (E:=E)
  rw [faces]
  refine ⟨fun s => E '' region s,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨x,hx,rfl⟩
  exact ⟨_,included i,rfl,by simpa⟩

def points : Bag := surface.toFinset.biUnion id

private def incident : List (Id × Id × Id) := [(0, 1, 2),(0, 1, 3),(0, 2, 3),(1, 2, 4),(3, 4, 6),(6, 7, 8),(5, 7, 10),(9, 10, 12),(12, 13, 15),(11, 14, 16),(13, 14, 18),(18, 19, 21),(17, 20, 22),(19, 20, 24),(24, 25, 27),(23, 26, 28),(25, 26, 30),(30, 31, 33),(29, 32, 34),(31, 32, 36),(35, 36, 37)]

theorem vertices_check : ∀ v ∈ points, ∃ i j k : Id, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    v ∈ (t i).bag ∧ v ∈ (t j).bag ∧ v ∈ (t k).bag := by
  have check : ∀ v ∈ points, ∃ p ∈ incident, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      v ∈ (t p.1).bag ∧ v ∈ (t p.2.1).bag ∧ v ∈ (t p.2.2).bag := by decide +kernel
  intro v hv
  obtain ⟨p,_,hp⟩ := check v hv
  exact ⟨_,_,_,hp⟩

theorem corners : Corners (frontier U) = (fun v => E (pt v)) '' ↑points := by
  have bagInj : Function.Injective (fun i => (t i).bag) :=
    fun _ _ he => Ainj (congrArg (fun s => E '' region s) he)
  unfold Corners
  rw [faces]
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,ij,ik,jk,⟨y,yi,rfl⟩,⟨z,zj,ez⟩,⟨w,wk,ew⟩⟩
    obtain rfl := E.injective ez
    obtain rfl := E.injective ew
    have hc : ((t i).bag ∩ (t j).bag ∩ (t k).bag).card ≤ 1 := by
      by_cases h : 2 ≤ ((t i).bag ∩ (t j).bag).card
      · exact mesh.third _ (included i) _ (included j)
          (bagInj.ne (mt (congrArg A) ij)) h _ (included k)
          (bagInj.ne (mt (congrArg A) ik)) (bagInj.ne (mt (congrArg A) jk))
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    obtain ⟨v,hv,eq⟩ := vertex_of_one (region_inter (region_inter yi zj) wk) hc
    exact ⟨v,Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (included k),
      (Finset.mem_inter.mp hv).2⟩,congrArg E eq.symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,j,k,ij,ik,jk,vi,vj,vk⟩ := vertices_check v hv
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,Ainj.ne ij,Ainj.ne ik,Ainj.ne jk,
      ⟨_,vertex_mem vi,rfl⟩,⟨_,vertex_mem vj,rfl⟩,⟨_,vertex_mem vk,rfl⟩⟩

theorem count : (Corners (frontier U)).ncard = 21 := by
  rw [corners,Set.ncard_image_of_injective (f:=fun v => E (pt v)) _ (E.injective.comp pt_inj),Set.ncard_coe_finset]
  decide +kernel

theorem nc : ¬ Convex ℝ U := by
  intro hc
  have mem (v : V) (h : ∃ t ∈ chain, v ∈ t.bag) : E (pt v) ∈ U := by
    obtain ⟨t,ht,hv⟩ := h
    exact ⟨_,mem_solid.mpr ⟨t,ht,vertex_mem hv⟩,rfl⟩
  have hh := hc (mem (-1,-1,-2) (by decide +kernel)) (mem (0,0,0) (by decide +kernel))
    (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  refine missing smallD (K:=K) (v:=(-1,-1,-1)) ?_ ?_ hh
  · intro x hx
    obtain ⟨t,ht,hh⟩ := mem_solid.mp hx
    have test : ∀ t ∈ chain, (-1,-1,-1) ∉ t.bag := by decide +kernel
    exact hh _ (test t ht)
  · rw [encode,encode]
    norm_num [hat,oscill,pt,R,noise,residue,max_def,min_def]

theorem rank : FullRank lattice := by
  refine ⟨by decide,?_,3,by decide,?_⟩
  · intro a b ha hb
    simp only [lattice,residue,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢
    omega
  · rintro ⟨x,y,z⟩
    simp [lattice,residue,show (3:ℕ) = 2+1 from rfl]
    omega

theorem polygon_faces : Faces (frontier U) = PolygonFaces (frontier U) := by
  apply atlas.polygon_faces
  intro i _
  exact polygon_triangle (Triple.disk E (ok i) (size _ (included i))) (flat i)
    ⟨_,_,_,Triple.form smallD (ok i)⟩

end Block

/-- Proposition 1, including rationality and the ambient lattice. -/
theorem proposition1 :
    ∃ K : Set P, Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank (fun l : V => (l.1 + 2*l.2.1 + 2*l.2.2) % 3 = 0) ∧
      Tiles (fun l : V => (l.1 + 2*l.2.1 + 2*l.2.2) % 3 = 0) K ∧
      (Corners (frontier K)).ncard = 21 ∧ (Faces (frontier K)).ncard = 38 ∧
      DistinctDisks (frontier K) ∧ (∀ F ∈ Faces (frontier K), RationalTriangle F) ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      ¬ FedorovIncidences (frontier K) ∧ ¬ WholeFaceIsomorphism (frontier K) ∧
      ¬ HasGrouping (Faces (frontier K)) := by
  obtain ⟨h₁,h₂⟩ := no_cell_grouping Block.obstructionU
  refine ⟨Block.U,?_,image_ball Block.ball Block.E,Block.nc,Block.rank,
    warp_tiles Block.smallD Block.periodic Block.tiles,Block.count,?_,?_,
    Block.triangles,Block.polygon_faces,h₁,h₂,Block.obstructionU⟩
  · exact deformed_poly (solid_compact _) (solid_interior (by decide : Block.chain ≠ []))
      (solid_regular _) Block.t Block.coverT Block.ok Block.smallD
  · rw [Block.faces,Set.ncard_range_of_injective Block.Ainj,Nat.card_eq_fintype_card]
    exact Fintype.card_fin 38
  · exact Block.atlas.disks (fun i _ => Triple.disk Block.E (Block.ok i) (Block.size _ (Block.included i)))

end Fedorov
