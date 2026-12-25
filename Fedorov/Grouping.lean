module

public import Fedorov.Graph

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A necessary condition for a whole-face cell grouping. We allow arbitrary labels
on the faces, even disconnected groups. An embedding of the model skeleton must
send every edge point into two groups and every vertex into three. -/
noncomputable section
namespace Fedorov
open Set Topology

abbrev Family := Set (Set P)

def patch (F : Family) (color : Set P → ℕ) (i : ℕ) : Set P :=
  {x | ∃ A ∈ F, color A = i ∧ x ∈ A}

def double (U : ℕ → Set P) : Set P :=
  {x | ∃ i j, i ≠ j ∧ x ∈ U i ∧ x ∈ U j}

def triple (U : ℕ → Set P) : Set P :=
  {x | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ U i ∧ x ∈ U j ∧ x ∈ U k}

/-- The incidence constraints on a realization of one model skeleton. -/
def SkeletonTrace (Z : Set P) (F : Family) : Prop :=
  ∃ (color : Set P → ℕ) (f : P → P),
    ContinuousOn f (skeleton Z) ∧ InjOn f (skeleton Z) ∧
    MapsTo f (skeleton Z) (double (patch F color)) ∧
    ∀ a, Extreme Z a → f a ∈ triple (patch F color)

/-- Even this relaxation of a regular cell isomorphism will be impossible. -/
def HasGrouping (F : Family) : Prop := ∃ k : Kind, SkeletonTrace (poly k) F

structure Mesh (B T : List Bag) : Prop where
  narrow : Narrow B
  sub : ∀ s ∈ T, ∃ t ∈ B, s ⊆ t
  pair : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (s ∩ t).card ≤ 2
  third : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → 2 ≤ (s ∩ t).card →
    ∀ u ∈ T, s ≠ u → t ≠ u → (s ∩ t ∩ u).card ≤ 1

/-- Each face is covered by its own triangles. A homeomorphism allows a simultaneous
deformation of the entire mesh, including the edges. -/
def Refines (E : P ≃ₜ P) (T : List Bag) (F : Family) : Prop :=
  ∃ owner : Bag → Set P, ∀ A ∈ F, ∀ x ∈ A, ∃ t ∈ T, owner t = A ∧ E.symm x ∈ region t

theorem mesh_transfer {B T : List Bag} (h : Mesh B T) {E : P ≃ₜ P} {F : Family}
    (refineF : Refines E T F) {Z : Set P} (trace : SkeletonTrace Z F) :
    ∃ f : P → P, ContinuousOn f (skeleton Z) ∧ InjOn f (skeleton Z) ∧
      MapsTo f (skeleton Z) (net B) ∧ ∀ a, Extreme Z a → ∃ v, f a = pt v := by
  obtain ⟨owner,ho⟩ := refineF
  obtain ⟨color,f,hc,hi,hm,ht⟩ := trace
  have lift {x i} (hx : x ∈ patch F color i) :
      ∃ s ∈ T, color (owner s) = i ∧ E.symm x ∈ region s := by
    obtain ⟨A,hA,hcol,ha⟩ := hx
    obtain ⟨t,tm,eq,hx⟩ := ho A hA x ha
    exact ⟨t,tm,by rw [eq,hcol],hx⟩
  refine ⟨E.symm ∘ f,E.symm.continuous.comp_continuousOn hc,
    fun _ hx _ hy he => hi hx hy (E.symm.injective he),?_,?_⟩
  · intro a ha
    obtain ⟨i,j,ne,xi,xj⟩ := hm ha
    obtain ⟨s,hs,rfl,xs⟩ := lift xi
    obtain ⟨t,ht',rfl,xt⟩ := lift xj
    obtain ⟨b,hb,sb⟩ := h.sub s hs
    have e := h.pair s hs t ht' (fun e => ne (by rw [e]))
    exact mem_iUnion₂.mpr ⟨s ∩ t, wire_iff.mpr ⟨b,hb,
      Finset.Subset.trans Finset.inter_subset_left sb,e⟩,region_inter xs xt⟩
  · intro a ha
    obtain ⟨i,j,l,ij,il,jl,xi,xj,xl⟩ := ht a ha
    obtain ⟨s,hs,rfl,xs⟩ := lift xi
    obtain ⟨t,ht',rfl,xt⟩ := lift xj
    obtain ⟨u,hu,rfl,xu⟩ := lift xl
    have e : (s ∩ t ∩ u).card ≤ 1 := by
      by_cases hst : 2 ≤ (s ∩ t).card
      · exact h.third s hs t ht' (fun e => ij (by rw [e])) hst u hu
          (fun e => il (by rw [e])) (fun e => jl (by rw [e]))
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    obtain ⟨v,_,eq⟩ := vertex_of_one (region_inter (region_inter xs xt) xu) e
    exact ⟨v,eq⟩

/-- Lemma 1 for any model with the stated incidences. The interval of a
vertex is the set of times met by its vertex and its assigned open edges. -/
theorem skeleton_width {B T : List Bag} (h : Mesh B T) {E : P ≃ₜ P} {F : Family}
    (refineF : Refines E T F) {Z : Set P} (trace : SkeletonTrace Z F) :
    PathwidthLE (Adjacent Z) 3 := by
  obtain ⟨f,hc,hi,hm,ht⟩ := mesh_transfer h refineF trace
  apply cluster_width h.narrow (fun a : Vertices Z => f '' arm Z a.val)
  · rintro a _ ⟨x,hx,rfl⟩; exact hm (arm_sub a.property hx)
  · intro a
    obtain ⟨v,hv⟩ := ht a.val a.property
    exact ⟨v,a.val,arm_contains _ _,hv⟩
  · intro a
    exact (arm_connected _ _).image f (hc.mono (arm_sub a.property))
  · intro a b hab
    rw [← image_union]
    exact (arm_union hab).image f
      (hc.mono (union_subset (arm_sub a.property) (arm_sub b.property)))
  · rintro a b _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    obtain rfl := hi (arm_sub b.property hy) (arm_sub a.property hx) eq
    exact Subtype.ext (arm_disjoint a.property b.property hx hy)

theorem obstruction {B T : List Bag} (h : Mesh B T) {E : P ≃ₜ P} {F : Family}
    (refineF : Refines E T F) : ¬ HasGrouping F := by
  rintro ⟨k,trace⟩
  obtain ⟨m⟩ := lemma2 (model_graph k)
  exact m.not_width_three (skeleton_width h refineF trace)

/-- Alternate proof applying the interval argument directly to geometric
branch sets in the realization of the target polyhedron. -/
theorem geometric_obstruction {B T : List Bag} (h : Mesh B T) {E : P ≃ₜ P} {F : Family}
    (refineF : Refines E T F) : ¬ HasGrouping F := by
  rintro ⟨k,trace⟩
  obtain ⟨f,hc,hi,hm,ht⟩ := mesh_transfer h refineF trace
  exact no_embedding h.narrow (all_five k) hc hi hm ht

theorem triangle_refines (E : P ≃ₜ P) (T : List Bag) :
    Refines E T {A | ∃ t ∈ T, A = E '' region t} := by
  refine ⟨fun t => E '' region t,?_⟩
  rintro _ ⟨t,ht,rfl⟩ _ ⟨x,hx,rfl⟩
  exact ⟨t,ht,rfl,by simpa⟩

end Fedorov
