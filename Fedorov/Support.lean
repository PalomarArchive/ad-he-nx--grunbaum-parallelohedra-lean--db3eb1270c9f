module

public import Fedorov.Triangle
public import Fedorov.Five

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! From the Euclidean convex hull to its actual maximal planar faces. -/
noncomputable section
namespace Fedorov
open Set Topology

theorem lin_linear (n : P) : IsLinearMap ℝ (lin n) :=
  ⟨lin_add n,fun a x => lin_smul n x a⟩

theorem model_closed (G) : IsClosed (model G) :=
  (((sums G).finite_toSet.image pt).isCompact_convexHull (𝕜 := ℝ)).isClosed

theorem sum_in_model {G v} (h : v ∈ sums G) : pt v ∈ model G :=
  subset_convexHull ℝ _ ⟨v,h,rfl⟩

theorem extreme_sum {G x} (h : Extreme (model G) x) :
    ∃ a ∈ sums G, x = pt a := by
  obtain ⟨hx,_,n,_,hn⟩ := h
  by_contra! hne
  have lt : pt '' {v | v ∈ sums G} ⊆ {y | lin n y < lin n x} := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨h₁,h₂⟩ := hn _ (sum_in_model hv)
    apply lt_of_le_of_ne h₁
    intro he
    have := h₂ he
    rw [segment_same] at this
    exact hne _ hv (show pt v = x from this).symm
  have hs : model G ⊆ {y | lin n y < lin n x} :=
    convexHull_min lt (convex_halfSpace_lt (lin_linear _) _)
  exact lt_irrefl (lin n x) (hs hx)

theorem support_frontier {Z : Set P} {n : P} {d : ℝ} (hn : n ≠ 0)
    (h : ∀ x ∈ Z, lin n x ≤ d) : Z ∩ plane n d ⊆ frontier Z := by
  rintro x ⟨hx,he⟩
  refine ⟨subset_closure hx,?_⟩
  intro hi
  change lin n x = d at he
  have hcl := segment_subset_closure_openSegment (left_mem_segment ℝ x (x+n))
  obtain ⟨z,hz,r,s,_,hs,eq,rfl⟩ := mem_closure_iff.mp hcl _ isOpen_interior hi
  have bad := h _ (interior_subset hz)
  rw [lin_mix,lin_add,he] at bad
  nlinarith [mul_pos hs (lin_pos hn),congrArg (fun t => t*d) eq]

/-- A face certificate gives a supporting plane and three noncollinear points on it. -/
structure Cap where
  n : V
  d : ℤ
  a : V
  b : V
  c : V
  deriving DecidableEq, Repr

namespace Cap

def wall (p : Cap) := plane (pt p.n) p.d
def face (G) (p : Cap) := model G ∩ p.wall
def on (p : Cap) (v : V) := dot p.n v = p.d
instance (p v) : Decidable (on p v) := by unfold on; infer_instance

def valid (G) (p : Cap) :=
  p.n ≠ 0 ∧ p.a ∈ sums G ∧ p.b ∈ sums G ∧ p.c ∈ sums G ∧
  p.on p.a ∧ p.on p.b ∧ p.on p.c ∧ cross (p.b-p.a) (p.c-p.a) ≠ 0 ∧
  ∀ v ∈ sums G, dot p.n v ≤ p.d
instance (G p) : Decidable (valid G p) := by unfold valid; infer_instance

theorem valid.flat {G p} (h : valid G p) : Flat p.wall (face G p) := by
  obtain ⟨hn,ha,hb,hc,ea,eb,ec,cn,_⟩ := h
  have tr := flat_hull3 hn ea eb ec cn
  have st : tri (pt p.a) (pt p.b) (pt p.c) ⊆ model G := by
    apply convexHull_min _ (convex_convexHull _ _)
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact sum_in_model ha
    · exact sum_in_model hb
    · exact sum_in_model hc
  have sub : tri (pt p.a) (pt p.b) (pt p.c) ⊆ face G p := subset_inter st tr.sub
  have ne : (inside p.wall (face G p)).Nonempty := by
    obtain ⟨x,hx⟩ := tr.ne
    obtain ⟨y,_,hy⟩ := mem_closure_iff.mp (tr.dense hx) univ isOpen_univ (mem_univ _)
    exact ⟨y,inside_mono sub hy⟩
  exact flat_of_convex (fun h => hn (pt_inj (h.trans pt_zero.symm))) inter_subset_right
    ((convex_convexHull _ _).inter (plane_convex _ _)) ne

theorem valid.mem {G p} (h : valid G p) : face G p ∈ Faces (frontier (model G)) := by
  have sub : model G ⊆ {x | lin (pt p.n) x ≤ p.d} := by
    apply convexHull_min _ (convex_halfSpace_le (lin_linear _) _)
    rintro _ ⟨v,hv,rfl⟩
    have := h.2.2.2.2.2.2.2.2 v hv
    simpa [mem_setOf_eq] using this
  have hn : pt p.n ≠ 0 := fun he => h.1 (pt_inj (he.trans pt_zero.symm))
  refine ⟨support_frontier hn (fun _ hx => sub hx),⟨_,h.flat⟩,?_⟩
  rintro B inc surf ⟨J,f⟩
  have eq := h.flat.unique f.plane (inc.trans f.sub)
  exact subset_inter (surf.trans (model_closed G).frontier_subset)
    (f.sub.trans eq.symm.subset)

theorem at_face {G p v} (hv : v ∈ sums G) (hp : on p v) : pt v ∈ face G p := by
  exact ⟨sum_in_model hv,show lin (pt p.n) (pt v) = (p.d:ℝ) by simp [show dot p.n v = p.d from hp]⟩

theorem along {G p a b} (ha : a ∈ sums G) (hb : b ∈ sums G) (ea : on p a) (eb : on p b) :
    segment ℝ (pt a) (pt b) ⊆ face G p :=
  ((convex_convexHull ℝ _).inter (plane_convex _ _)).segment_subset (at_face ha ea) (at_face hb eb)

def diff (p q : Cap) := ¬ q.on p.a ∨ ¬ q.on p.b ∨ ¬ q.on p.c
instance (p q) : Decidable (diff p q) := by unfold diff; infer_instance

theorem diff.ne {G p q} (h : diff p q) (hp : valid G p) : face G p ≠ face G q := by
  intro e
  have f {v} (hv : v ∈ sums G) (he : p.on v) : q.on v := by
    have hm := at_face hv he
    rw [e] at hm
    have ht : lin (pt q.n) (pt v) = (q.d:ℝ) := hm.2
    simpa [on] using ht
  obtain ⟨_,a,b,c,ha,hb,hc,_⟩ := hp
  rcases h with h|h|h
  · exact h (f a ha)
  · exact h (f b hb)
  · exact h (f c hc)

end Cap

theorem alternative_midpoint {G a b c} (hab : Exposes (model G) (pt a) (pt b))
    (hc : c ∈ sums G) (hd : a+b-c ∈ sums G) : pt c ∈ segment ℝ (pt a) (pt b) := by
  have hm : (1/2:ℝ) • pt a + (1/2:ℝ) • pt b ∈ openSegment ℝ (pt c) (pt (a+b-c)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [pt_sub,pt_add]; ext <;> simp <;> ring
  exact (hab.capture (sum_in_model hc) (sum_in_model hd) hm
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩).1

theorem segment_collinear {a b c : V} (h : pt c ∈ segment ℝ (pt a) (pt b)) :
    cross (b-a) (c-a) = 0 := by
  obtain ⟨r,s,_,_,he,eq⟩ := h
  apply pt_inj
  rw [pt_cross,pt_sub,pt_sub,pt_zero,← eq,show r = 1-s by linarith]
  ext <;> simp [cross] <;> ring

end Fedorov
