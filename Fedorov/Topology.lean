module

public import Fedorov.Simplex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Convex hulls, stars, density and the ball used at the start of a shelling. -/
noncomputable section
namespace Fedorov
open Set Topology

theorem vertex_mem {v : V} {s : Bag} (hv : v ∈ s) : pt v ∈ region s := by
  apply region_mono (Finset.singleton_subset_iff.mpr hv)
  rw [singleton_region]
  exact rfl

theorem hull_eq {s : Bag} (hs : Regular s) : region s = convexHull ℝ (pt '' ↑s) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨hw,he⟩ := reconstruct hx
    rw [← he]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hw.nn v) hw.one
      (fun v hv => subset_convexHull ℝ _ ⟨v,hv,rfl⟩)
  · exact convexHull_min (by rintro _ ⟨v,hv,rfl⟩; exact vertex_mem hv) (region_convex hs)

theorem compact_region {s : Bag} (hs : Regular s) : IsCompact (region s) := by
  rw [hull_eq hs]
  exact (s.finite_toSet.image pt).isCompact_convexHull (𝕜 := ℝ)

def star (s : Bag) : Set P := {x | ∀ v ∈ s, 0 < hat x v}

theorem open_star (s : Bag) : IsOpen (star s) := by
  simp only [star, Set.setOf_forall]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (continuous_hat v)

theorem star_sub {s t : Bag} {x : P} (hx : x ∈ star s) (ht : x ∈ region t) : s ⊆ t :=
  fun v hv => mem_of_pos ht (hx v hv)

theorem star_region {x : P} {t : Cell} (h : x ∈ star t.bag) : x ∈ region t.bag := by
  obtain ⟨u,hu⟩ := exists_region x
  rwa [Finset.eq_of_subset_of_card_le (star_sub h hu) (by simp)]

theorem full_point {s : Bag} (hs : Regular s) (h : s.Nonempty) :
    ∃ x ∈ region s, x ∈ star s := by
  let w := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hp : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr h
  have hw : Weights s w := by
    refine ⟨fun v => ?_,fun v hv => by simp [w,hv],?_⟩
    · unfold w; split <;> positivity
    · rw [Finset.sum_congr (s₂ := s) (g := fun _ => (s.card : ℝ)⁻¹) rfl
        (fun v hv => if_pos hv)]
      simp [hp.ne']
  refine ⟨bary s w, ?_, ?_⟩
  · intro v hv; rw [hs w hw, hw.off v hv]
  · intro v hv; rw [hs w hw]; simp [w,hv,hp]

theorem hat_combo {s : Bag} (hs : Regular s) {x y : P} (hx : x ∈ region s) (hy : y ∈ region s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (i : V) :
    hat (a • x + b • y) i = a * hat x i + b * hat y i := by
  let w := fun v => a * hat x v + b * hat y v
  obtain ⟨u,ux⟩ := reconstruct hx
  obtain ⟨v,vy⟩ := reconstruct hy
  have hw : Weights s w := by
    refine ⟨fun j => add_nonneg (mul_nonneg ha (hat_nn x j)) (mul_nonneg hb (hat_nn y j)), ?_, ?_⟩
    · intro j hj; simp [w,hx j hj,hy j hj]
    · simp [w,Finset.sum_add_distrib,← Finset.mul_sum,u.one,v.one,hab]
  have e : bary s w = a • x + b • y := by
    simp only [bary,w,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    change a • bary s (hat x) + b • bary s (hat y) = _
    rw [ux,vy]
  rw [← e,hs w hw]

theorem dense_star {s : Bag} (hs : Regular s) (h : s.Nonempty) :
    region s ⊆ closure (region s ∩ star s) := by
  intro x hx
  obtain ⟨y,hy,hpos⟩ := full_point hs h
  apply mem_of_mem_of_subset (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
  apply closure_mono
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨region_convex hs hx hy ha.le hb.le hab, ?_⟩
  intro i hi
  rw [hat_combo hs hx hy ha.le hb.le hab]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hat_nn x i)) (mul_pos hb (hpos i hi))

theorem Cell.nonempty (t : Cell) : t.bag.Nonempty := Finset.card_pos.mp (by simp)

theorem Cell.interior_nonempty (t : Cell) : (interior (region t.bag)).Nonempty := by
  obtain ⟨x,_,hx⟩ := full_point t.reg t.nonempty
  exact ⟨x, interior_maximal (fun _ h => star_region (t:=t) h) (open_star t.bag) hx⟩

def Ball3 (K : Set P) : Prop := Nonempty (K ≃ₜ Metric.closedBall (0:P) 1)

theorem Cell.ball (t : Cell) : Ball3 (region t.bag) := by
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (region_convex t.reg) t.interior_nonempty (compact_region t.reg).isBounded
  rw [(closed_region _).closure_eq] at h
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

def carrier (T : List Bag) : Set P := {x | ∃ s ∈ T, x ∈ region s}

theorem closed_carrier (T : List Bag) : IsClosed (carrier T) := by
  induction T with
  | nil => simp [carrier]
  | cons s T ih =>
    have e : carrier (s::T) = region s ∪ carrier T := by
      ext; simp [carrier,or_and_right, exists_or]
    rw [e]
    exact (closed_region s).union ih

theorem carrier_cons (s : Bag) (T : List Bag) : carrier (s::T) = region s ∪ carrier T := by
  ext; simp [carrier,or_and_right, exists_or]

theorem carrier_sub {s : Bag} {T : List Bag} (hs : s ∈ T) : region s ⊆ carrier T :=
  fun _ hx => ⟨s,hs,hx⟩

theorem support_nhd {x : P} {s : Bag} (hx : x ∈ region s) :
    ∃ U : Set P, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ t, y ∈ region t → x ∈ region t := by
  classical
  let t := s.filter (fun v => 0 < hat x v)
  refine ⟨star t,open_star t,fun v hv => (Finset.mem_filter.mp hv).2,?_⟩
  intro y hy u hu v hv
  by_contra hn
  have hp := lt_of_le_of_ne (hat_nn x v) (Ne.symm hn)
  exact hv (star_sub hy hu (Finset.mem_filter.mpr ⟨mem_of_pos hx hp,hp⟩))

end Fedorov
