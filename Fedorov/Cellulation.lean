module

public import Fedorov.SupportsFive
public import Fedorov.Arcs

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Two ways of specifying the proposed identification of boundary complexes.
Even the incidence and regularity conditions alone suffice for the obstruction. -/
noncomputable section
namespace Fedorov
open Set Topology

/-- A necessary part of a regular cell isomorphism, stated in terms of just the
vertices, the edge arcs, and their incidences with patches. Surjectivity onto
used colors, disk topology of patches and connectedness can all be dropped. -/
def FedorovIncidences (S : Set P) : Prop :=
  ∃ k : Kind, Nonempty (ArcGrouping (poly k) S)

theorem FedorovIncidences.relax {S} (h : FedorovIncidences S) : HasGrouping (Faces S) := by
  obtain ⟨k,⟨g⟩⟩ := h
  exact g.relax (model_incidence k)

/-- A boundary homeomorphism carries each facet of a model onto a union
of whole target faces with one label. -/
def WholeFaceIsomorphism (S : Set P) : Prop :=
  ∃ (k : Kind) (h : ↥(frontier (poly k)) ≃ₜ ↥S) (color : Set P → ℕ),
    ∀ A ∈ Faces (frontier (poly k)), ∃ i,
      {y | ∃ x : ↥(frontier (poly k)), x.val ∈ A ∧ (h x).val = y} = patch (Faces S) color i

theorem WholeFaceIsomorphism.incidence {S} (h : WholeFaceIsomorphism S) :
    FedorovIncidences S := by
  classical
  obtain ⟨k,φ,c,hφ⟩ := h
  let T := frontier (poly k)
  let f : P → P := fun x => if h : x ∈ T then (φ ⟨x,h⟩).val else 0
  have act {x} (hx : x ∈ T) : f x = (φ ⟨x,hx⟩).val := dif_pos hx
  have inj : InjOn f T := by
    intro x hx y hy he
    rw [act hx,act hy] at he
    exact congrArg Subtype.val (φ.injective (Subtype.ext he))
  have cont : ContinuousOn f T := by
    rw [continuousOn_iff_continuous_restrict]
    have eq : T.domRestrict f = Subtype.val ∘ φ := funext (fun x => act x.property)
    rw [eq]
    exact continuous_subtype_val.comp φ.continuous
  choose! label hlabel using hφ
  have image (A) (hA : A ∈ Faces T) : f '' A = patch (Faces S) c (label A) := by
    rw [← hlabel A hA]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hA.1 hx⟩,hx,(act (hA.1 hx)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx,act x.property⟩
  have sub (e) (he : e ∈ pieces (poly k)) : spanEdge e ⊆ T := by
    apply Subset.trans _ (model_incidence k).sub
    rw [piece_cover]
    exact subset_biUnion_of_mem he
  refine ⟨k,⟨c,label,?_,f,fun _ => f,fun _ _ => rfl,fun _ _ => rfl,
    fun e he => cont.mono (sub e he),?_,?_⟩⟩
  · intro A hA B hB eq
    apply (inj.image_eq_image_iff hA.1 hB.1).mp
    rw [image A hA,image B hB,eq]
  · intro e he d hd x hx y hy eq
    exact inj (sub e he hx) (sub d hd hy) eq
  · intro e he A hA hs x hx
    rw [← image A hA]
    exact mem_image_of_mem f (hs hx)

theorem no_cell_grouping {S} (h : ¬ HasGrouping (Faces S)) :
    ¬ FedorovIncidences S ∧ ¬ WholeFaceIsomorphism S :=
  ⟨fun g => h g.relax,fun g => h g.incidence.relax⟩

end Fedorov
