module

public import Fedorov.Boundary
public import Fedorov.Polygonal
public import Fedorov.Parity
public import Fedorov.Cellulation

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The integer construction and the main existence theorem. -/
noncomputable section
namespace Fedorov
open Set Topology

/-- A compact solid equal to the closure of its interior, with a boundary
made of finitely many closed Euclidean triangles. -/
def Polyhedral (K : Set P) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ closure (interior K) = K ∧
  ∃ (ι : Type) (_ : Finite ι) (a b c : ι → P), frontier K = ⋃ i, tri (a i) (b i) (c i)

theorem solid_compact (T : List Cell) : IsCompact (solid T) := by
  apply compact_carrier
  intro t ht
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ht
  exact c.reg

theorem solid_interior {T : List Cell} (hne : T ≠ []) : (interior (solid T)).Nonempty := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hne
  exact t.interior_nonempty.mono (interior_mono (fun _ hx => mem_solid.mpr ⟨t,ht,hx⟩))

theorem solid_regular (T : List Cell) : closure (interior (solid T)) = solid T := by
  refine Subset.antisymm (closure_minimal interior_subset (solid_compact T).isClosed) ?_
  intro x hx
  obtain ⟨c,hc,xc⟩ := mem_solid.mp hx
  have sub : region c.bag ⊆ solid T := fun _ h => mem_solid.mpr ⟨c,hc,h⟩
  apply closure_mono (interior_mono sub)
  rw [(region_convex c.reg).closure_interior_eq_closure_of_nonempty_interior c.interior_nonempty]
  exact subset_closure xc

theorem triangles_poly {K : Set P} (ck : IsCompact K) (ik : (interior K).Nonempty)
    (rk : closure (interior K) = K) {ι : Type} [Finite ι] {A : ι → Set P}
    (cov : frontier K = ⋃ i, A i) (tr : ∀ i, ∃ a b c, A i = tri a b c) : Polyhedral K := by
  choose a b c h using tr
  exact ⟨ck,ik,rk,ι,inferInstance,a,b,c,by simpa only [h] using cov⟩

theorem Integer.polyhedral : Polyhedral Integer.K := by
  let T := Integer.surface.toFinset
  apply triangles_poly (solid_compact Integer.chain) (solid_interior (by decide : Integer.chain ≠ []))
    (solid_regular Integer.chain) (A:=fun t : T => region t.val)
  · change frontier Integer.K = _
    rw [Integer.front]
    ext x; simp [carrier,T]
  · rintro ⟨t,ht⟩
    have hm := List.mem_toFinset.mp ht
    obtain ⟨a,b,c,_,_,_,e⟩ := Finset.card_eq_three.mp (Integer.size t hm)
    refine ⟨pt a,pt b,pt c,?_⟩
    change region t = _
    rw [hull_eq (Integer.regular t hm),e]
    simp [tri,Set.image_insert_eq]

def DistinctDisks (S : Set P) : Prop :=
  (∀ A ∈ Faces S, IsDisk A) ∧
  ∀ A ∈ Faces S, ∀ B ∈ Faces S, ∀ H, IsPlane H → A ⊆ H → B ⊆ H → A = B

theorem Integer.distinct : DistinctDisks (frontier Integer.K) := by
  unfold DistinctDisks
  rw [Integer.face_set]
  constructor
  · rintro _ ⟨i,rfl⟩; exact Integer.disks i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ H h ai bj
    exact congrArg Integer.face (Integer.wall_inj (((Integer.flat i).unique h ai).trans
      ((Integer.flat j).unique h bj).symm))

theorem Integer.unpaired (J : Type) : ¬ Nonempty (Pairing (frontier Integer.K) J) := by
  rintro ⟨p⟩
  have h := p.even Integer.atlas
  rw [Fintype.card_fin] at h
  exact Nat.not_even_bit1 6 h

theorem Integer.rank : FullRank Integer.lattice := by
  refine ⟨by decide,?_,2,by decide,?_⟩
  · intro a b ha hb
    simp only [Integer.lattice,Integer.residue,Prod.fst_sub] at ha hb ⊢
    omega
  · intro v
    simp [Integer.lattice,Integer.residue,two_smul]
    omega

/-- Theorem 1. The translation set is exactly 2ℤ × ℤ × ℤ. Both the
incidence formulation and the boundary-homeomorphism formulation fail.
The final clause separately excludes every translated pairing. -/
theorem theorem1 :
    ∃ K : Set P, Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank (fun l : V => l.1 % 2 = 0) ∧ Tiles (fun l : V => l.1 % 2 = 0) K ∧
      (∃ W : Bag, W.card = 14 ∧ Corners (frontier K) = pt '' ↑W) ∧
      (Corners (frontier K)).ncard = 14 ∧
      (Edges (frontier K)).ncard = 25 ∧ StraightEdges (frontier K) ∧
      (Faces (frontier K)).ncard = 13 ∧ DistinctDisks (frontier K) ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      ¬ FedorovIncidences (frontier K) ∧ ¬ WholeFaceIsomorphism (frontier K) ∧
      ¬ HasGrouping (Faces (frontier K)) ∧
      ∀ J : Type, ¬ Nonempty (Pairing (frontier K) J) := by
  obtain ⟨h₁,h₂⟩ := no_cell_grouping Integer.no_grouping
  refine ⟨Integer.K,Integer.polyhedral,Integer.ball,Integer.nonconvex,Integer.rank,Integer.tiles,
    ⟨Integer.corners,Integer.vertex_count,Integer.vertices⟩,?_,Integer.edge_count,
    Integer.straight,Integer.face_count,Integer.distinct,Integer.polygon_faces,
    h₁,h₂,Integer.no_grouping,Integer.unpaired⟩
  rw [Integer.vertices,ncard_image_of_injective _ pt_inj,ncard_coe_finset,Integer.vertex_count]

end Fedorov
