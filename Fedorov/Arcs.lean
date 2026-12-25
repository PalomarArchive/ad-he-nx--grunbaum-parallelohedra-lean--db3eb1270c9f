module

public import Fedorov.Incidence
public import Fedorov.Grouping

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Regular arcs on the target surface. We index an undirected edge once and
include each vertex as a degenerate segment. No map of the whole graph is
assumed. It will be constructed from the individual arc parametrizations. -/
noncomputable section
namespace Fedorov
open Set Topology

abbrev Endpoints := P × P

def pieces (Z : Set P) : Set Endpoints :=
  {e | (Extreme Z e.1 ∧ e.1 = e.2) ∨ (Rib Z e.1 e.2 ∧ WellOrderingRel e.1 e.2)}

def spanEdge (e : Endpoints) := segment ℝ e.1 e.2

theorem finite_pieces (G) : (pieces (model G)).Finite := by
  let W := pt '' {v | v ∈ sums G}
  have hw : W.Finite := (sums G).finite_toSet.image pt
  have incl {x} (hx : Extreme (model G) x) : x ∈ W := by
    obtain ⟨v,hv,rfl⟩ := extreme_sum hx
    exact ⟨_,hv,rfl⟩
  apply (hw.prod hw).subset
  rintro ⟨a,b⟩ (⟨ha,eq⟩|⟨h,_⟩)
  · change a = b at eq; subst b
    exact ⟨incl ha,incl ha⟩
  exact ⟨incl h.first,incl h.last⟩

theorem piece_cover (Z) : skeleton Z = ⋃ e ∈ pieces Z, spanEdge e := by
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro (hx|⟨a,b,he,hx⟩)
    · exact ⟨(x,x),Or.inl ⟨hx,rfl⟩,left_mem_segment ..⟩
    rcases trichotomous_of WellOrderingRel a b with l|h|l
    · exact ⟨(a,b),Or.inr ⟨he,l⟩,hx⟩
    · exact False.elim (he.ne h)
    exact ⟨(b,a),Or.inr ⟨he.symm,l⟩,by change x ∈ segment ℝ b a; rwa [segment_symm]⟩
  rintro ⟨⟨a,b⟩,(⟨ha,eq⟩|⟨he,_⟩),hx⟩
  · change a = b at eq; subst b
    change x ∈ segment ℝ a a at hx
    rw [segment_same] at hx
    exact Or.inl ((show x=a from hx).symm ▸ ha)
  exact Or.inr ⟨a,b,he,hx⟩

private theorem finite_glue {I : Set Endpoints} (h : I.Finite) {f : P → P}
    (c : ∀ e ∈ I, ContinuousOn f (spanEdge e)) :
    ContinuousOn f (⋃ e ∈ I, spanEdge e) := by
  have cl (e) : IsClosed (spanEdge e) := by
    unfold spanEdge
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  induction I, h using Set.Finite.induction_on with
  | empty => simp
  | @insert e I _ hf ih =>
    rw [biUnion_insert]
    exact (c e (mem_insert _ _)).union_of_isClosed
      (ih (fun a ha => c a (mem_insert_of_mem _ ha))) (cl _) (hf.isClosed_biUnion (fun _ _ => cl _))

/-- The vertex, edge and face data used from a combinatorial isomorphism.
Each original face has one patch label. Distinct model facets name different
patches. The closed edge arcs respect endpoints and face incidences. The
condition on coincidences says that each arc is simple, the vertices are
distinct and different arcs can meet only at corresponding endpoints. -/
structure ArcGrouping (Z S : Set P) where
  color : Set P → ℕ
  label : Set P → ℕ
  labels : InjOn label (Faces (frontier Z))
  vertex : P → P
  arc : Endpoints → P → P
  start : ∀ e ∈ pieces Z, arc e e.1 = vertex e.1
  finish : ∀ e ∈ pieces Z, arc e e.2 = vertex e.2
  regular : ∀ e ∈ pieces Z, ContinuousOn (arc e) (spanEdge e)
  coincidence : ∀ e ∈ pieces Z, ∀ d ∈ pieces Z, ∀ x ∈ spanEdge e, ∀ y ∈ spanEdge d,
    arc e x = arc d y → x = y
  incident : ∀ e ∈ pieces Z, ∀ A ∈ Faces (frontier Z), spanEdge e ⊆ A →
    MapsTo (arc e) (spanEdge e) (patch (Faces S) color (label A))

namespace ArcGrouping

variable {Z S : Set P} (g : ArcGrouping Z S)

private theorem at_endpoint {e x} (he : e ∈ pieces Z) (hx : x ∈ spanEdge e)
    (hv : Extreme Z x) : g.arc e x = g.vertex x := by
  rcases he with ⟨h,eq⟩|⟨h,l⟩
  · unfold spanEdge at hx
    rw [← eq,segment_same] at hx
    rw [show x = e.1 from hx]
    exact g.start e (Or.inl ⟨h,eq⟩)
  rcases hv.endpoint h hx with e1|e2
  · rw [e1]; exact g.start _ (Or.inr ⟨h,l⟩)
  · rw [e2]; exact g.finish _ (Or.inr ⟨h,l⟩)

private theorem interior_edge {e x} (he : e ∈ pieces Z) (hx : x ∈ spanEdge e)
    (hv : ¬ Extreme Z x) :
    Rib Z e.1 e.2 ∧ WellOrderingRel e.1 e.2 ∧ x ∈ openSegment ℝ e.1 e.2 := by
  rcases he with ⟨h,eq⟩|⟨h,l⟩
  · unfold spanEdge at hx
    rw [← eq,segment_same] at hx
    exact False.elim (hv ((show x=e.1 from hx).symm ▸ h))
  refine ⟨h,l,?_⟩
  obtain ⟨r,s,hr,hs,eq,ex⟩ := hx
  rcases hr.eq_or_lt with h₁|h₁
  · rw [← ex,← h₁,show s=1 by linarith,zero_smul,one_smul,zero_add] at hv
    exact False.elim (hv h.last)
  rcases hs.eq_or_lt with h₂|h₂
  · rw [← ex,← h₂,show r=1 by linarith,zero_smul,one_smul,add_zero] at hv
    exact False.elim (hv h.first)
  exact ⟨r,s,h₁,h₂,eq,ex⟩

theorem compatible {e d x} (he : e ∈ pieces Z) (hd : d ∈ pieces Z)
    (hx : x ∈ spanEdge e) (hy : x ∈ spanEdge d) : g.arc e x = g.arc d x := by
  by_cases hv : Extreme Z x
  · rw [g.at_endpoint he hx hv,g.at_endpoint hd hy hv]
  obtain ⟨a,l,h⟩ := interior_edge he hx hv
  obtain ⟨b,m,k⟩ := interior_edge hd hy hv
  have eq := arm_disjoint a.first b.first
    (x:=x) (Or.inr ⟨_,a,l,h⟩) (Or.inr ⟨_,b,m,k⟩)
  have last : e.2 = d.2 := by
    have q := (b.supp.capture a.supp.1 a.supp.2.1 h hy).2
    exact (a.last.endpoint b q).resolve_left (fun h => a.ne (eq.trans h.symm))
  rw [show e=d from Prod.ext eq last]

/-- Paste the arcs along their endpoints by a finite closed cover. -/
theorem glue (fin : (pieces Z).Finite) :
    ∃ f : P → P, ContinuousOn f (skeleton Z) ∧ InjOn f (skeleton Z) ∧
      ∀ e ∈ pieces Z, EqOn f (g.arc e) (spanEdge e) := by
  classical
  have pick : ∀ x ∈ skeleton Z, ∃ e ∈ pieces Z, x ∈ spanEdge e := by
    intro x hx
    rw [piece_cover] at hx
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨e,he,hx⟩
  choose! p hp hx using pick
  let f := fun x => g.arc (p x) x
  have eq : ∀ e ∈ pieces Z, EqOn f (g.arc e) (spanEdge e) := by
    intro e he x xm
    have xs : x ∈ skeleton Z := by rw [piece_cover]; exact mem_iUnion₂.mpr ⟨e,he,xm⟩
    exact g.compatible (hp x xs) he (hx x xs) xm
  refine ⟨f,?_,?_,eq⟩
  · rw [piece_cover]
    exact finite_glue fin (fun e he => (g.regular e he).congr (eq e he))
  · intro x xs y ys h
    exact g.coincidence _ (hp x xs) _ (hp y ys) _ (hx x xs) _ (hx y ys) h

theorem trace (g : ArcGrouping Z S) (fin : (pieces Z).Finite) (inc : Incidence Z) :
    SkeletonTrace Z (Faces S) := by
  obtain ⟨f,hc,hi,eq⟩ := g.glue fin
  have hit {e x} (he : e ∈ pieces Z) (hx : x ∈ spanEdge e)
      {A} (hA : A ∈ Faces (frontier Z)) (hs : spanEdge e ⊆ A) :
      f x ∈ patch (Faces S) g.color (g.label A) := by
    rw [eq e he hx]
    exact g.incident _ he _ hA hs hx
  have three (a) (ha : Extreme Z a) : f a ∈ triple (patch (Faces S) g.color) := by
    obtain ⟨A,hA,B,hB,C,hC,ab,ac,bc,xa,xb,xc⟩ := inc.vertex a ha
    have vh {D} (hD : D ∈ Faces (frontier Z)) (xD : a ∈ D) :
        f a ∈ patch (Faces S) g.color (g.label D) :=
      hit (e:=(a,a)) (Or.inl ⟨ha,rfl⟩) (left_mem_segment ..) hD
        (by change segment ℝ a a ⊆ D; rwa [segment_same,singleton_subset_iff])
    exact ⟨_,_,_,fun h => ab (g.labels hA hB h),fun h => ac (g.labels hA hC h),
      fun h => bc (g.labels hB hC h),vh hA xa,vh hB xb,vh hC xc⟩
  refine ⟨g.color,f,hc,hi,?_,three⟩
  intro x hx
  rw [piece_cover] at hx
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
  rcases he with ⟨ha,ex⟩|⟨hr,hl⟩
  · unfold spanEdge at hx
    rw [← ex,segment_same] at hx
    obtain ⟨i,j,_,ij,_,_,xi,xj,_⟩ := three x ((show x=e.1 from hx).symm ▸ ha)
    exact ⟨i,j,ij,xi,xj⟩
  obtain ⟨A,hA,B,hB,ab,sa,sb⟩ := inc.edge _ _ hr
  have he : e ∈ pieces Z := Or.inr ⟨hr,hl⟩
  exact ⟨_,_,fun h => ab (g.labels hA hB h),hit he hx hA sa,hit he hx hB sb⟩

theorem relax {k : Kind} (g : ArcGrouping (poly k) S) (inc : Incidence (poly k)) :
    HasGrouping (Faces S) :=
  ⟨k,g.trace (finite_pieces (directions k)) inc⟩

/-- Mesh form of Lemma 1. This applies to every finite model having the two
incidence properties, with no restriction to the five explicit models. -/
theorem lemma1 {B T : List Bag} (h : Mesh B T) {E : P ≃ₜ P}
    (refineF : Refines E T (Faces S)) (g : ArcGrouping Z S)
    (fin : (pieces Z).Finite) (inc : Incidence Z) :
    PathwidthLE (Adjacent Z) 3 :=
  skeleton_width h refineF (g.trace fin inc)

end ArcGrouping

end Fedorov
