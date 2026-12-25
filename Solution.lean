module

public import Fedorov

@[expose] public section

namespace Fedorov

/-- Section 5.5. On one and the same tile, a pairing into twenty pairs
exists and every translated pairing has at least twenty pairs. -/
theorem minimum_twenty_pairs :
    ∃ (K : Set P) (L : V → Prop), Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank L ∧ Tiles L K ∧ DistinctDisks (frontier K) ∧ (Faces (frontier K)).ncard = 2368 ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      (∃ J : Type, ∃ _ : Fintype J, Fintype.card J = 20 ∧ Nonempty (Pairing (frontier K) J)) ∧
      ∀ J : Type, Pairing (frontier K) J → Finite J ∧ 20 ≤ Nat.card J := by
  exact ⟨Semi.U, Semi.L, Semi.polyhedron, image_ball Semi.ball3 Semi.E, Semi.nonconvex,
    ⟨Semi.rank.1, Semi.rank.2.1, 72, by decide, Semi.rank.2.2⟩, Semi.tiling,
    Semi.disks, Semi.count, Semi.polygon_faces,
    ⟨↥Semi.stepsSet, inferInstance, Semi.twenty_pairs⟩, fun _ => Semi.universal⟩

end Fedorov

/-! Axiom dependencies of the comparison targets. -/

#print axioms Fedorov.theorem1
#print axioms Fedorov.proposition1
#print axioms Fedorov.proposition2
#print axioms Fedorov.minimum_twenty_pairs
