module

public import Fedorov.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Maximal planar faces of a finite polyhedral surface. Relative neighborhoods
discard isolated points and line segments belonging to other planes. -/
noncomputable section
namespace Fedorov
open Set Topology

def plane (n : P) (d : ℝ) : Set P := {x | lin n x = d}
def IsPlane (H : Set P) := ∃ n : P, ∃ d : ℝ, n ≠ 0 ∧ H = plane n d

def inside (H A : Set P) : Set P :=
  {x | x ∈ H ∧ ∃ U : Set P, IsOpen U ∧ x ∈ U ∧ U ∩ H ⊆ A}

structure Flat (H A : Set P) : Prop where
  plane : IsPlane H
  ne : A.Nonempty
  sub : A ⊆ H
  dense : A ⊆ closure (inside H A)

def Faces (S : Set P) : Set (Set P) :=
  {A | A ⊆ S ∧ (∃ H, Flat H A) ∧ ∀ B, A ⊆ B → B ⊆ S → (∃ H, Flat H B) → B ⊆ A}

@[fun_prop] theorem lin_cont (n : P) : Continuous (lin n) := by
  unfold lin; fun_prop

theorem lin_pos {x : P} (hx : x ≠ 0) : 0 < lin x x := by
  unfold lin
  by_contra! h
  have h₁ : x.1 = 0 := by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2,sq_nonneg x.1]
  have h₂ : x.2.1 = 0 := by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2,sq_nonneg x.1]
  have h₃ : x.2.2 = 0 := by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2,sq_nonneg x.1]
  exact hx (Prod.ext h₁ (Prod.ext h₂ h₃))

theorem IsPlane.closed {H} (h : IsPlane H) : IsClosed H := by
  obtain ⟨n,d,_,rfl⟩ := h
  exact isClosed_eq (lin_cont _) continuous_const

theorem plane_convex (n : P) (d : ℝ) : Convex ℝ (plane n d) := by
  intro x hx y hy a b _ _ h
  change lin n x = d at hx
  change lin n y = d at hy
  change lin n _ = d
  rw [lin_mix,hx,hy,← add_mul,h,one_mul]

theorem plane_proportional {n m : P} {d e : ℝ} (hn : n ≠ 0) (hm : m ≠ 0)
    (sub : plane n d ⊆ plane m e) :
    ∃ r : ℝ, r ≠ 0 ∧ (∀ x, lin m x = r * lin n x) ∧ e = r*d := by
  let x := (d / lin n n) • n
  have hnn := (lin_pos hn).ne'
  have hx : lin n x = d := by unfold x; rw [lin_smul,div_mul_cancel₀ _ hnn]
  have hy : lin m x = e := sub hx
  let r := lin m n / lin n n
  have he (v : P) : lin m v = r * lin n v := by
    let u := v - (lin n v / lin n n) • n
    have hu : lin n u = 0 := by unfold u; rw [lin_sub,lin_smul,div_mul_cancel₀ _ hnn,sub_self]
    have hi : lin m (x+u) = e := sub (show lin n (x+u) = d by rw [lin_add,hx,hu,add_zero])
    rw [lin_add,hy] at hi
    have hz : lin m u = 0 := by linarith
    unfold u at hz
    rw [lin_sub,lin_smul,sub_eq_zero] at hz
    rw [hz]; unfold r; ring
  have hr : r ≠ 0 := by
    intro hr
    have h := he m
    rw [hr,zero_mul] at h
    exact (lin_pos hm).ne' h
  exact ⟨r,hr,he,by rw [← hy,he,hx]⟩

theorem plane_eq_of_sub {H J : Set P} (h : IsPlane H) (k : IsPlane J) (sub : H ⊆ J) : H = J := by
  obtain ⟨n,d,hn,rfl⟩ := h
  obtain ⟨m,e,hm,rfl⟩ := k
  obtain ⟨r,hr,he,rfl⟩ := plane_proportional hn hm sub
  apply Subset.antisymm sub
  intro x hx
  change lin m x = r*d at hx
  rw [he] at hx
  exact mul_left_cancel₀ hr hx

theorem plane_local {H J U : Set P} (h : IsPlane H) (k : IsPlane J)
    (ho : IsOpen U) (hne : (U ∩ H).Nonempty) (sub : U ∩ H ⊆ J) : H = J := by
  apply plane_eq_of_sub h k
  obtain ⟨n,d,_,rfl⟩ := h
  obtain ⟨m,e,_,rfl⟩ := k
  obtain ⟨x,ux,hx⟩ := hne
  have he : lin m x = e := sub ⟨ux,hx⟩
  intro y hy
  have hf := segment_subset_closure_openSegment (left_mem_segment ℝ x y)
  obtain ⟨z,uz,hz⟩ := mem_closure_iff.mp hf U ho ux
  have hz' : lin m z = e := sub ⟨uz,(plane_convex n d).segment_subset hx hy
    (openSegment_subset_segment _ _ _ hz)⟩
  obtain ⟨a,b,_,hb,heq,eq⟩ := hz
  rw [← eq,lin_mix,he] at hz'
  change lin m y = e
  apply mul_left_cancel₀ hb.ne'
  linear_combination hz' - e*heq

theorem inside_mono {H A B : Set P} (sub : A ⊆ B) : inside H A ⊆ inside H B := by
  rintro x ⟨hx,U,ho,hu,hs⟩
  exact ⟨hx,U,ho,hu,hs.trans sub⟩

theorem Flat.unique {H J A : Set P} (h : Flat H A) (j : IsPlane J) (sj : A ⊆ J) : H = J := by
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨y,_,hy,U,ho,hu,hs⟩ := mem_closure_iff.mp (h.dense hx) univ isOpen_univ (mem_univ _)
  exact plane_local h.plane j ho ⟨y,hu,hy⟩ (hs.trans sj)

theorem Flat.remove {A H J C : Set P} (h : Flat H A) (hj : IsPlane J) (hne : H ≠ J)
    (hc : IsClosed C) (sub : A ⊆ J ∪ C) : A ⊆ C := by
  intro x hx
  by_contra hnc
  obtain ⟨y,yc,hy,U,ho,hu,hs⟩ := mem_closure_iff.mp (h.dense hx) Cᶜ hc.isOpen_compl hnc
  apply hne
  apply plane_local h.plane hj (ho.inter hc.isOpen_compl) ⟨y,⟨hu,yc⟩,hy⟩
  rintro z ⟨⟨zu,zc⟩,zh⟩
  exact (sub (hs ⟨zu,zh⟩)).resolve_right zc

theorem flat_of_convex {n : P} {d : ℝ} {A : Set P} (hn : n ≠ 0)
    (sub : A ⊆ plane n d) (hc : Convex ℝ A)
    (ne : (inside (plane n d) A).Nonempty) : Flat (plane n d) A := by
  obtain ⟨y,hy,U,ho,hu,hs⟩ := ne
  refine ⟨⟨n,d,hn,rfl⟩,⟨y,hs ⟨hu,hy⟩⟩,sub,?_⟩
  intro x hx
  apply mem_of_mem_of_subset (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
  apply closure_mono
  rintro _ ⟨a,b,ha,hb,eq,rfl⟩
  let f := fun z : P => b⁻¹ • (z - a • x)
  refine ⟨plane_convex n d (sub hx) hy ha.le hb.le eq,f ⁻¹' U,
    ho.preimage (by unfold f; fun_prop),?_,?_⟩
  · simpa [f,inv_smul_smul₀ hb.ne'] using hu
  · rintro z ⟨hz,hzn⟩
    have hxi : lin n x = d := sub hx
    have hf : f z ∈ plane n d := by
      change lin n (b⁻¹ • (z - a • x)) = d
      change lin n z = d at hzn
      rw [lin_smul,lin_sub,hzn,lin_smul,hxi]
      apply mul_left_cancel₀ hb.ne'
      rw [mul_inv_cancel_left₀ hb.ne']
      linear_combination -d * eq
    have h := hc hx (hs ⟨hz,hf⟩) ha.le hb.le eq
    simpa [f,smul_inv_smul₀ hb.ne'] using h

/-- A finite family fills the surface, and each plane occurs only once. -/
structure Atlas {ι : Type} (I : Finset ι) (A H : ι → Set P) (S : Set P) : Prop where
  cover : S = ⋃ i ∈ I, A i
  flat : ∀ i ∈ I, Flat (H i) (A i)
  closed : ∀ i ∈ I, IsClosed (A i)
  distinct : ∀ i ∈ I, ∀ j ∈ I, H i = H j → i = j

theorem flat_cover {ι : Type} {I : Finset ι} {A H : ι → Set P} {B J : Set P}
    (flat : ∀ i ∈ I, Flat (H i) (A i)) (cl : ∀ i ∈ I, IsClosed (A i))
    (diff : ∀ i ∈ I, ∀ j ∈ I, H i = H j → i = j)
    (b : Flat J B) (sub : B ⊆ ⋃ i ∈ I, A i) : ∃ i ∈ I, J = H i ∧ B ⊆ A i := by
  classical
  let good := I.filter (fun i => J = H i)
  let U := ⋃ i ∈ good, A i
  have closedU : IsClosed U := isClosed_biUnion_finset (fun i hi => cl i (Finset.mem_filter.mp hi).1)
  have filter : ∀ D ⊆ I, B ⊆ (⋃ i ∈ D, A i) ∪ U → B ⊆ U := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a D ha ih =>
      intro incl allB
      obtain ⟨ai,di⟩ := Finset.insert_subset_iff.mp incl
      rw [Finset.set_biUnion_insert,union_assoc] at allB
      apply ih di
      by_cases he : J = H a
      · have au : A a ⊆ U := subset_biUnion_of_mem (Finset.mem_filter.mpr ⟨ai,he⟩ : a ∈ good)
        exact allB.trans (union_subset (au.trans subset_union_right) (Subset.refl _))
      · exact b.remove (flat a ai).plane he
          ((isClosed_biUnion_finset (fun i hi => cl i (di hi))).union closedU)
          (allB.trans (union_subset_union (flat a ai).sub (Subset.refl _)))
  have h := filter I (Finset.Subset.refl _) (sub.trans subset_union_left)
  obtain ⟨x,hx⟩ := b.ne
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (h hx)
  obtain ⟨im,he⟩ := Finset.mem_filter.mp hi
  refine ⟨i,im,he,?_⟩
  intro y hy
  obtain ⟨j,hj,hjy⟩ := mem_iUnion₂.mp (h hy)
  obtain ⟨jm,he'⟩ := Finset.mem_filter.mp hj
  exact diff j jm i im (he'.symm.trans he) ▸ hjy

theorem Atlas.faces {ι : Type} {I : Finset ι} {A H : ι → Set P} {S : Set P} (h : Atlas I A H S) :
    Faces S = A '' (I : Set ι) := by
  have incl (i) (hi : i ∈ I) : A i ⊆ S := by rw [h.cover]; exact subset_biUnion_of_mem hi
  have find {B J} (b : Flat J B) (sub : B ⊆ S) :=
    flat_cover h.flat h.closed h.distinct b (sub.trans h.cover.subset)
  ext B
  constructor
  · rintro ⟨sub,⟨J,b⟩,max⟩
    obtain ⟨i,hi,_,hb⟩ := find b sub
    exact ⟨i,hi,Subset.antisymm (max _ hb (incl i hi) ⟨_,h.flat i hi⟩) hb⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨incl i hi,⟨_,h.flat i hi⟩,?_⟩
    rintro B sub bs ⟨J,b⟩
    obtain ⟨j,hj,he,hb⟩ := find b bs
    have eq := (h.flat i hi).unique b.plane (sub.trans b.sub)
    rw [h.distinct i hi j hj (eq.trans he)]
    exact hb

theorem Atlas.inj {ι : Type} {I : Finset ι} {A H : ι → Set P} {S : Set P}
    (h : Atlas I A H S) : InjOn A ↑I := by
  intro i hi j hj he
  exact h.distinct i hi j hj ((h.flat i hi).unique (h.flat j hj).plane
    (he.subset.trans (h.flat j hj).sub))

end Fedorov
