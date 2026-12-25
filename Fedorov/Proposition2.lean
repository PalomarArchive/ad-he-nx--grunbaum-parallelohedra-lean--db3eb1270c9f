module

public import Fedorov.CrossFaces

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov

theorem Semi.polygon_faces : Faces (frontier Semi.U) = PolygonFaces (frontier Semi.U) := by
  apply Semi.atlas.polygon_faces
  intro i _
  exact polygon_triangle (Triple.disk Semi.E (Semi.reg i) (Semi.sz i)) (Semi.flat i)
    ⟨_,_,_,Triple.form Semi.smallD (Semi.reg i)⟩

theorem Semi.universal {J : Type} (p : Pairing (frontier Semi.U) J) :
    Finite J ∧ 20 ≤ Nat.card J := by
  letI : Finite J := p.finite Semi.atlas
  letI := Fintype.ofFinite J
  exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card]; exact Semi.lower_bound p⟩

/-- Proposition 2. Coordinates are expressed in quarter-unit lengths.
The existence and universal clauses refer to the very same geometric surface. -/
theorem proposition2 :
    ∃ (K : Set P) (L : V → Prop), Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank L ∧ Tiles L K ∧ DistinctDisks (frontier K) ∧ (Faces (frontier K)).ncard = 2368 ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      (∃ J : Type, ∃ _ : Fintype J, Fintype.card J = 1184 ∧ Nonempty (Pairing (frontier K) J)) ∧
      ∀ J : Type, Pairing (frontier K) J → Finite J ∧ 20 ≤ Nat.card J := by
  refine ⟨Semi.U,Semi.L,Semi.polyhedron,image_ball Semi.ball3 Semi.E,Semi.nonconvex,
    ⟨Semi.rank.1,Semi.rank.2.1,72,by decide,Semi.rank.2.2⟩,Semi.tiling,Semi.disks,Semi.count,
    Semi.polygon_faces,
    ⟨Semi.Ix,inferInstance,?_,Semi.single_pairs⟩,fun _ => Semi.universal⟩
  simp [Semi.Ix,Semi.Row,Semi.TileIx]

end Fedorov
