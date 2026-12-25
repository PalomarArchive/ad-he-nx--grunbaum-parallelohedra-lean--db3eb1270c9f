module

public import Fedorov.Polygons

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Identification with maximal planar polygonal disks. A planar polygonal disk
admits a finite cover by nondegenerate triangles in its plane. -/
noncomputable section
namespace Fedorov
open Set Topology

def PolygonalDisk (A : Set P) : Prop :=
  IsDisk A ∧ ∃ H : Set P, ∃ T : Family, T.Finite ∧ T.Nonempty ∧ ⋃₀ T = A ∧
    ∀ B ∈ T, Flat H B ∧ ∃ a b c, B = tri a b c

def PolygonFaces (S : Set P) : Family :=
  {A | A ⊆ S ∧ PolygonalDisk A ∧
    ∀ B, A ⊆ B → B ⊆ S → PolygonalDisk B → B ⊆ A}

theorem PolygonalDisk.flat {A} (h : PolygonalDisk A) : ∃ H, Flat H A := by
  obtain ⟨_,H,T,_,⟨B,hB⟩,rfl,f⟩ := h
  have b := (f B hB).1
  refine ⟨H,b.plane,b.ne.mono (subset_sUnion_of_mem hB),?_,?_⟩
  · rintro x ⟨C,hC,hx⟩; exact (f C hC).1.sub hx
  · rintro x ⟨C,hC,hx⟩
    exact closure_mono (inside_mono (subset_sUnion_of_mem hC)) ((f C hC).1.dense hx)

theorem polygon_triangle {A H} (d : IsDisk A) (f : Flat H A)
    (t : ∃ a b c, A = tri a b c) : PolygonalDisk A := by
  refine ⟨d,H,{A},finite_singleton _,singleton_nonempty _,sUnion_singleton _,?_⟩
  intro B hB; rw [mem_singleton_iff.mp hB]; exact ⟨f,t⟩

theorem Atlas.polygon_faces {ι : Type} {I : Finset ι} {A H : ι → Set P} {S : Set P}
    (h : Atlas I A H S) (poly : ∀ i ∈ I, PolygonalDisk (A i)) :
    Faces S = PolygonFaces S := by
  ext B
  constructor
  · intro hb
    refine ⟨hb.1,?_,fun C sub cs cp => hb.2.2 _ sub cs cp.flat⟩
    rw [h.faces] at hb
    obtain ⟨i,hi,rfl⟩ := hb
    exact poly i hi
  · rintro ⟨sub,pol,max⟩
    obtain ⟨J,f⟩ := pol.flat
    obtain ⟨i,hi,_,hb⟩ := flat_cover h.flat h.closed h.distinct f (sub.trans h.cover.subset)
    have inc : A i ⊆ S := by rw [h.cover]; exact subset_biUnion_of_mem hi
    rw [h.faces]
    exact ⟨i,hi,Subset.antisymm (max _ hb inc (poly i hi)) hb⟩

theorem Integer.polygonal (i : Integer.Id) : PolygonalDisk (Integer.face i) := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (Integer.part_nonempty i)
  refine ⟨Integer.disks i,Integer.wall i,region '' {s | s ∈ Integer.parts i},
    (Integer.parts i).finite_toSet.image _,⟨_,mem_image_of_mem _ ht⟩,?_,?_⟩
  · ext x; simp [Integer.face,carrier]
  · rintro _ ⟨s,hs,rfl⟩
    have hm := Integer.part_sub i s hs
    obtain ⟨a,b,c,_,_,_,eq⟩ := Finset.card_eq_three.mp (Integer.size s hm)
    refine ⟨Integer.flat_piece i s hs,pt a,pt b,pt c,?_⟩
    rw [hull_eq (Integer.regular s hm),eq]
    simp [tri,Set.image_insert_eq]

theorem Integer.polygon_faces : Faces (frontier Integer.K) = PolygonFaces (frontier Integer.K) :=
  Integer.atlas.polygon_faces (fun i _ => Integer.polygonal i)

end Fedorov
