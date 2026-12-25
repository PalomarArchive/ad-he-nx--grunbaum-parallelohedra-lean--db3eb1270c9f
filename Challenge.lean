module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Face groupings of nonconvex parallelohedra

The surfaces below lie in real three-space. Faces are defined from the
boundary of a solid. Each of the examples also identifies those faces
with the maximal polygonal disks. The five convex models are given by
explicit lists of integer generators.
-/

@[expose] public section

noncomputable section
namespace Fedorov
open Set Topology

/-- Integer lattice coordinates. -/
abbrev V := ℤ × ℤ × ℤ

/-- Ambient three-space with the product norm. -/
abbrev P := ℝ × ℝ × ℝ

/-- Finite set of integer points. -/
abbrev Bag := Finset V

/-- Embed lattice points into real three-space. -/
def pt (v : V) : P := (v.1, v.2.1, v.2.2)

/-- Translate a solid by the lattice vector l. -/
def translate (l : V) (K : Set P) : Set P := {x | x - pt l ∈ K}

/-- An additive subgroup containing a positive multiple of the integer lattice. -/
def FullRank (L : V → Prop) : Prop :=
  L 0 ∧ (∀ a b, L a → L b → L (a-b)) ∧ ∃ n : ℕ, 0 < n ∧ ∀ v : V, L (n • v)

/-- The translates cover space and their interiors are pairwise disjoint. -/
def Tiles (L : V → Prop) (K : Set P) : Prop :=
  (∀ x, ∃ l, L l ∧ x ∈ translate l K) ∧
  ∀ l m, L l → L m → l ≠ m → Disjoint (interior (translate l K)) (interior (translate m K))

/-- The closed triangle spanned by three points. -/
def tri (a b c : P) := convexHull ℝ ({a,b,c} : Set P)

/-- A compact regular closed solid with nonempty interior and a finite triangulated boundary cover. -/
def Polyhedral (K : Set P) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ closure (interior K) = K ∧
  ∃ (ι : Type) (_ : Finite ι) (a b c : ι → P), frontier K = ⋃ i, tri (a i) (b i) (c i)

/-- Homeomorphism to a closed three-ball. -/
def Ball3 (K : Set P) : Prop := Nonempty (K ≃ₜ Metric.closedBall (0:P) 1)

/-- The model plane. -/
abbrev D2 := ℝ × ℝ

/-- The closed unit disk in the product norm. -/
abbrev Disk := ↥(Metric.closedBall (0:D2) 1)

/-- Homeomorphism to a closed two-disk. -/
def IsDisk (A : Set P) := Nonempty (A ≃ₜ Disk)

/-- The linear functional with normal n. -/
def lin (n x : P) := n.1*x.1 + n.2.1*x.2.1 + n.2.2*x.2.2

/-- Level set of a linear functional. -/
def plane (n : P) (d : ℝ) : Set P := {x | lin n x = d}

/-- An affine plane with a nonzero normal. -/
def IsPlane (H : Set P) := ∃ n : P, ∃ d : ℝ, n ≠ 0 ∧ H = plane n d

/-- Interior relative to the plane H. -/
def inside (H A : Set P) : Set P :=
  {x | x ∈ H ∧ ∃ U : Set P, IsOpen U ∧ x ∈ U ∧ U ∩ H ⊆ A}

/-- A nonempty planar set contained in the closure of its relative interior. -/
structure Flat (H A : Set P) : Prop where
  plane : IsPlane H
  ne : A.Nonempty
  sub : A ⊆ H
  dense : A ⊆ closure (inside H A)

/-- Maximal flat subsets of the surface. -/
def Faces (S : Set P) : Set (Set P) :=
  {A | A ⊆ S ∧ (∃ H, Flat H A) ∧ ∀ B, A ⊆ B → B ⊆ S → (∃ H, Flat H B) → B ⊆ A}

/-- Points common to at least three distinct faces. -/
def Corners (S : Set P) : Set P :=
  {x | ∃ A ∈ Faces S, ∃ B ∈ Faces S, ∃ C ∈ Faces S,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C}

/-- Nontrivial intersections of two different faces. -/
def Edges (S : Set P) : Set (Set P) :=
  {E | E.Nontrivial ∧ ∃ A ∈ Faces S, ∃ B ∈ Faces S, A ≠ B ∧ E = A ∩ B}

/-- Each edge is a segment whose endpoints are its only corners. -/
def StraightEdges (S : Set P) : Prop :=
  ∀ E ∈ Edges S, ∃ a b : P, a ≠ b ∧ E = segment ℝ a b ∧ E ∩ Corners S = {a,b}

/-- Each face is a disk and two different faces cannot lie in the same plane. -/
def DistinctDisks (S : Set P) : Prop :=
  (∀ A ∈ Faces S, IsDisk A) ∧
  ∀ A ∈ Faces S, ∀ B ∈ Faces S, ∀ H, IsPlane H → A ⊆ H → B ⊆ H → A = B

/-- A collection of subsets of three-space. -/
abbrev Family := Set (Set P)

/-- A disk covered by finitely many nondegenerate triangles in a common plane. -/
def PolygonalDisk (A : Set P) : Prop :=
  IsDisk A ∧ ∃ H : Set P, ∃ T : Family, T.Finite ∧ T.Nonempty ∧ ⋃₀ T = A ∧
    ∀ B ∈ T, Flat H B ∧ ∃ a b c, B = tri a b c

/-- Maximal polygonal disks contained in the surface. -/
def PolygonFaces (S : Set P) : Family :=
  {A | A ⊆ S ∧ PolygonalDisk A ∧
    ∀ B, A ⊆ B → B ⊆ S → PolygonalDisk B → B ⊆ A}

/-- A triangle with vertices having a common positive integer denominator. -/
def RationalTriangle (A : Set P) : Prop :=
  ∃ (m : ℕ) (u v w : V), 0 < m ∧ A = tri ((m:ℝ)⁻¹ • pt u) ((m:ℝ)⁻¹ • pt v) ((m:ℝ)⁻¹ • pt w)

/-- A linear functional is maximized precisely on the indicated segment in the convex model. -/
def Exposes (Z : Set P) (a b : P) : Prop :=
  a ∈ Z ∧ b ∈ Z ∧ ∃ n : P, lin n a = lin n b ∧
    ∀ x ∈ Z, lin n x ≤ lin n a ∧ (lin n x = lin n a → x ∈ segment ℝ a b)

/-- An exposed singleton. -/
def Extreme (Z : Set P) (a : P) := Exposes Z a a

/-- A nondegenerate exposed edge with extreme endpoints. -/
structure Rib (Z : Set P) (a b : P) : Prop where
  ne : a ≠ b
  first : Extreme Z a
  last : Extreme Z b
  supp : Exposes Z a b

/-- The vertices and edges of the convex model. -/
def skeleton (Z : Set P) := {x | Extreme Z x ∨ ∃ a b, Rib Z a b ∧ x ∈ segment ℝ a b}

/-- All subset sums of a list of integer generators. -/
def sums : List V → List V
  | [] => [0]
  | g::gs => sums gs ++ (sums gs).map (g+·)

/-- Convex hull of the generator subset sums. -/
def model (G : List V) : Set P := convexHull ℝ (pt '' {v | v ∈ sums G})

/-- The five Fedorov types. -/
inductive Kind where
  | box | prism | rhombic | elongated | truncated

/-- Explicit zonotope generators for the five types. -/
def directions : Kind → List V
  | .box => [(1,0,0),(0,1,0),(0,0,1)]
  | .prism => [(1,0,0),(0,1,0),(1,1,0),(0,0,1)]
  | .rhombic => [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
  | .elongated => [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1),(0,0,1)]
  | .truncated => [(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]

/-- The fixed convex model of a given type. -/
def poly (k : Kind) := model (directions k)

/-- The union of all faces with a specified label. -/
def patch (F : Family) (color : Set P → ℕ) (i : ℕ) : Set P :=
  {x | ∃ A ∈ F, color A = i ∧ x ∈ A}

/-- Points in at least two differently labelled patches. -/
def double (U : ℕ → Set P) : Set P :=
  {x | ∃ i j, i ≠ j ∧ x ∈ U i ∧ x ∈ U j}

/-- Points in at least three differently labelled patches. -/
def triple (U : ℕ → Set P) : Set P :=
  {x | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ U i ∧ x ∈ U j ∧ x ∈ U k}

/-- An embedded model skeleton in the double locus, with its vertices in the triple locus. -/
def SkeletonTrace (Z : Set P) (F : Family) : Prop :=
  ∃ (color : Set P → ℕ) (f : P → P),
    ContinuousOn f (skeleton Z) ∧ InjOn f (skeleton Z) ∧
    MapsTo f (skeleton Z) (double (patch F color)) ∧
    ∀ a, Extreme Z a → f a ∈ triple (patch F color)

/-- The relaxed skeleton condition for at least one of the five models. -/
def HasGrouping (F : Family) : Prop := ∃ k : Kind, SkeletonTrace (poly k) F

/-- Endpoints of an edge, repeated for a singleton vertex. -/
abbrev Endpoints := P × P

/-- All singleton vertices and one orientation of each exposed edge. -/
def pieces (Z : Set P) : Set Endpoints :=
  {e | (Extreme Z e.1 ∧ e.1 = e.2) ∨ (Rib Z e.1 e.2 ∧ WellOrderingRel e.1 e.2)}

/-- The segment between the endpoints of a piece. -/
def spanEdge (e : Endpoints) := segment ℝ e.1 e.2

/-- Label the model faces injectively and realize the model vertices and edges by compatible simple arcs respecting incidence with the whole-face patches. -/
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

/-- An incidence-preserving realization for at least one Fedorov type. -/
def FedorovIncidences (S : Set P) : Prop :=
  ∃ k : Kind, Nonempty (ArcGrouping (poly k) S)

/-- A boundary homeomorphism carrying every model face onto one patch of whole faces. -/
def WholeFaceIsomorphism (S : Set P) : Prop :=
  ∃ (k : Kind) (h : ↥(frontier (poly k)) ≃ₜ ↥S) (color : Set P → ℕ),
    ∀ A ∈ Faces (frontier (poly k)), ∃ i,
      {y | ∃ x : ↥(frontier (poly k)), x.val ∈ A ∧ (h x).val = y} = patch (Faces S) color i

/-- A patch labelled by its pair index and a Boolean side. -/
def part {J : Type} (S : Set P) (color : Set P → J × Bool) (k : J × Bool) : Set P :=
  {x | ∃ A ∈ Faces S, color A = k ∧ x ∈ A}

/-- A partition of the faces into connected patches related in pairs by translations. -/
structure Pairing (S : Set P) (J : Type) where
  color : Set P → J × Bool
  delta : J → P
  connected : ∀ k, IsConnected (part S color k)
  paired : ∀ j, (fun x => delta j + x) '' part S color (j,false) = part S color (j,true)

/-- Theorem 1. The integer tile has neither a grouping of Fedorov type nor a pairing by translations. -/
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
  sorry

/-- Proposition 1. A rational example with 38 triangular faces also excludes a grouping of Fedorov type. -/
theorem proposition1 :
    ∃ K : Set P, Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank (fun l : V => (l.1 + 2*l.2.1 + 2*l.2.2) % 3 = 0) ∧
      Tiles (fun l : V => (l.1 + 2*l.2.1 + 2*l.2.2) % 3 = 0) K ∧
      (Corners (frontier K)).ncard = 21 ∧ (Faces (frontier K)).ncard = 38 ∧
      DistinctDisks (frontier K) ∧ (∀ F ∈ Faces (frontier K), RationalTriangle F) ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      ¬ FedorovIncidences (frontier K) ∧ ¬ WholeFaceIsomorphism (frontier K) ∧
      ¬ HasGrouping (Faces (frontier K)) := by
  sorry

/-- Proposition 2. A tile admits a translated pairing, but every such pairing requires at least twenty pairs. -/
theorem proposition2 :
    ∃ (K : Set P) (L : V → Prop), Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank L ∧ Tiles L K ∧ DistinctDisks (frontier K) ∧ (Faces (frontier K)).ncard = 2368 ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      (∃ J : Type, ∃ _ : Fintype J, Fintype.card J = 1184 ∧ Nonempty (Pairing (frontier K) J)) ∧
      ∀ J : Type, Pairing (frontier K) J → Finite J ∧ 20 ≤ Nat.card J := by
  sorry

/-- Section 5.5. On one and the same tile, a pairing into twenty pairs
exists and every translated pairing has at least twenty pairs. -/
theorem minimum_twenty_pairs :
    ∃ (K : Set P) (L : V → Prop), Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧
      FullRank L ∧ Tiles L K ∧ DistinctDisks (frontier K) ∧ (Faces (frontier K)).ncard = 2368 ∧
      Faces (frontier K) = PolygonFaces (frontier K) ∧
      (∃ J : Type, ∃ _ : Fintype J, Fintype.card J = 20 ∧ Nonempty (Pairing (frontier K) J)) ∧
      ∀ J : Type, Pairing (frontier K) J → Finite J ∧ 20 ≤ Nat.card J := by
  sorry

end Fedorov
end
