module

public import Fedorov.TricubeMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The eight maximal polygonal disks of the L-shaped prism. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology
open Semi (Panel half halves)

set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

def n (i : Side) : V :=
  if i.val < 3 then (1,0,0) else if i.val < 6 then (0,1,0) else (0,0,1)

def d (i : Side) : ℤ := i.val % 3
def H (i) := plane (pt (n i)) (d i)

def bags (i : Side) :=
  (panels i).flatMap (fun p => [(half p false).bag,(half p true).bag])

theorem member {i t} : t ∈ bags i ↔ ∃ p ∈ panels i, ∃ b, t = (half p b).bag := by
  simp [bags,Bool.exists_bool]

theorem cover (i) : B i = carrier (bags i) := by
  have check : ∀ i, ∀ p ∈ panels i, p.w = 1 ∧ p.h = 1 := by decide +kernel
  ext x
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨b,hb⟩ := (halves (check i p hp).1 (check i p hp).2).mp hx
    exact ⟨_,member.mpr ⟨p,hp,b,rfl⟩,hb⟩
  · rintro ⟨t,ht,hx⟩
    obtain ⟨p,hp,b,rfl⟩ := member.mp ht
    exact ⟨p,hp,(halves (check i p hp).1 (check i p hp).2).mpr ⟨b,hx⟩⟩

theorem regular {i t} (h : t ∈ bags i) : Regular t := by
  obtain ⟨p,hp,b,rfl⟩ := member.mp h
  exact (Cell.reg _).sub (Semi.lower_sub _)

theorem sz {i t} (h : t ∈ bags i) : t.card = 3 := by
  obtain ⟨p,hp,b,rfl⟩ := member.mp h
  exact Semi.lower_size _

theorem disks (i) : IsDisk (B i) := by
  rw [cover]
  have peel : ∀ i, peels (bags i).reverse = true := by decide +kernel
  exact shell_disk (fun _ h => regular h) (fun _ h => sz h) (peel i)

theorem flat_piece {i t} (h : t ∈ bags i) : Flat (H i) (region t) := by
  have check : ∀ j, ∀ s ∈ bags j, n j ≠ 0 ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, s = {a,b,c} ∧ dot (n j) a = d j ∧
      dot (n j) b = d j ∧ dot (n j) c = d j ∧ cross (b-a) (c-a) ≠ 0 := by decide +kernel
  obtain ⟨hn,a,_,b,_,c,_,eq,ha,hb,hc,cn⟩ := check i t h
  rw [hull_eq (regular h),eq]
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
  exact flat_hull3 hn ha hb hc cn

theorem ne : ∀ i, bags i ≠ [] := by decide +kernel

theorem flat (i) : Flat (H i) (B i) := by
  rw [cover]
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (ne i)
  have f := flat_piece ht
  refine ⟨f.plane,f.ne.mono (carrier_sub ht),?_,?_⟩
  · rintro x ⟨s,hs,hx⟩; exact (flat_piece hs).sub hx
  · rintro x ⟨s,hs,hx⟩
    exact closure_mono (inside_mono (carrier_sub hs)) ((flat_piece hs).dense hx)

theorem atlas : Atlas Finset.univ B H (frontier K) := by
  refine ⟨by simpa using front,fun i _ => flat i,fun i _ => by rw [cover]; exact closed_carrier _,?_⟩
  have diff : ∀ i j : Side, i ≠ j → ∃ t ∈ bags i, ∃ v ∈ t, dot (n j) v ≠ d j := by decide +kernel
  intro i _ j _ he
  by_contra hn
  obtain ⟨t,ht,v,hv,hne⟩ := diff i j hn
  have hm := (flat_piece ht).sub (vertex_mem hv)
  rw [he] at hm
  change lin (pt (n j)) (pt v) = (d j : ℝ) at hm
  simp [hne] at hm

theorem polygon (i : Side) : PolygonalDisk (B i) := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (ne i)
  refine ⟨disks i,H i,region '' {s | s ∈ bags i},(bags i).finite_toSet.image _,
    ⟨_,mem_image_of_mem _ ht⟩,?_,?_⟩
  · rw [cover]; ext x; simp [carrier]
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨a,b,c,_,_,_,eq⟩ := Finset.card_eq_three.mp (sz hs)
    refine ⟨flat_piece hs,pt a,pt b,pt c,?_⟩
    rw [hull_eq (regular hs),eq]
    simp [tri,Set.image_insert_eq]

theorem polyhedral : Polyhedral K := by
  have cv : Convex ℝ (poly .prism) := convex_convexHull _ _
  have ck : IsCompact K := by rw [← E_body]; exact compact.image E.continuous
  have ik : (interior K).Nonempty := by
    rw [← E_body,← E.image_interior]; exact int_nonempty.image _
  have rk : closure (interior K) = K := by
    rw [← E_body,← E.image_interior,← E.image_closure,
      cv.closure_interior_eq_closure_of_nonempty_interior int_nonempty,compact.isClosed.closure_eq]
  let T := (Finset.univ : Finset Side).biUnion fun i => (bags i).toFinset
  apply triangles_poly ck ik rk (A:=fun t : T => region t.val)
  · rw [front]
    ext x; simp [cover,carrier,T]
    grind
  · rintro ⟨t,ht⟩
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp ht
    have hm := List.mem_toFinset.mp h
    obtain ⟨a,b,c,_,_,_,eq⟩ := Finset.card_eq_three.mp (sz hm)
    refine ⟨pt a,pt b,pt c,?_⟩
    change region t = _
    rw [hull_eq (regular hm),eq]
    simp [tri,Set.image_insert_eq]

end Fedorov.Tricube
