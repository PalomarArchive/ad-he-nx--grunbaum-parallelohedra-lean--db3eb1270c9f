module

public import Fedorov.Width
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Geometric models. An edge is an exposed nondegenerate segment with exposed endpoints.
All supporting functionals used for the finite certificates have integer coefficients. -/
noncomputable section
namespace Fedorov
open Set Topology

def lin (n x : P) := n.1*x.1 + n.2.1*x.2.1 + n.2.2*x.2.2
def dot (n x : V) := n.1*x.1 + n.2.1*x.2.1 + n.2.2*x.2.2

@[simp] theorem lin_cast (n x : V) : lin (pt n) (pt x) = dot n x := by simp [lin,dot,pt]
theorem lin_mix (n x y : P) (a b : ℝ) :
    lin n (a • x + b • y) = a*lin n x + b*lin n y := by
  simp [lin]; ring
theorem lin_add (n x y : P) : lin n (x+y) = lin n x + lin n y := by
  simp [lin]; ring
theorem lin_sub (n x y : P) : lin n (x-y) = lin n x - lin n y := by
  simp [lin]; ring
theorem lin_smul (n x : P) (a : ℝ) : lin n (a • x) = a * lin n x := by
  simp [lin]; ring

/-- Precisely the points of the segment maximize a linear functional. -/
def Exposes (Z : Set P) (a b : P) : Prop :=
  a ∈ Z ∧ b ∈ Z ∧ ∃ n : P, lin n a = lin n b ∧
    ∀ x ∈ Z, lin n x ≤ lin n a ∧ (lin n x = lin n a → x ∈ segment ℝ a b)

def Extreme (Z : Set P) (a : P) := Exposes Z a a

structure Rib (Z : Set P) (a b : P) : Prop where
  ne : a ≠ b
  first : Extreme Z a
  last : Extreme Z b
  supp : Exposes Z a b

def skeleton (Z : Set P) := {x | Extreme Z x ∨ ∃ a b, Rib Z a b ∧ x ∈ segment ℝ a b}

theorem Rib.symm {Z a b} (e : Rib Z a b) : Rib Z b a := by
  obtain ⟨ha,hb,n,he,h⟩ := e.supp
  refine ⟨e.ne.symm,e.last,e.first,hb,ha,n,he.symm,?_⟩
  intro x hx
  rw [← he,segment_symm]
  exact h x hx

theorem Exposes.capture {Z a b u v x} (h : Exposes Z a b)
    (hu : u ∈ Z) (hv : v ∈ Z) (hx : x ∈ openSegment ℝ u v)
    (hs : x ∈ segment ℝ a b) : u ∈ segment ℝ a b ∧ v ∈ segment ℝ a b := by
  obtain ⟨_,_,n,e,f⟩ := h
  have he : lin n x = lin n a := by
    obtain ⟨r,s,_,_,hr,eq⟩ := hs
    rw [← eq,lin_mix,← e,← add_mul,hr,one_mul]
  obtain ⟨r,s,hr,hs,eq,ex⟩ := hx
  rw [← ex,lin_mix] at he
  have h1 := (f u hu).1
  have h2 := (f v hv).1
  have zero : r*(lin n a-lin n u) + s*(lin n a-lin n v) = 0 := by
    linear_combination lin n a * eq - he
  have rp := mul_nonneg hr.le (sub_nonneg.mpr h1)
  have sp := mul_nonneg hs.le (sub_nonneg.mpr h2)
  exact ⟨(f u hu).2 (by
    by_contra! hne
    linarith [mul_pos hr (sub_pos.mpr (lt_of_le_of_ne h1 hne))]),
    (f v hv).2 (by
    by_contra! hne
    linarith [mul_pos hs (sub_pos.mpr (lt_of_le_of_ne h2 hne))])⟩

theorem Extreme.not_between {Z a b x} (h : Extreme Z x) (e : Rib Z a b) :
    x ∉ openSegment ℝ a b := by
  intro hx
  have h' : Exposes Z x x := h
  have := h'.capture e.supp.1 e.supp.2.1 hx (left_mem_segment ..)
  rw [segment_same] at this
  exact e.ne ((show a=x from this.1).trans (show b=x from this.2).symm)

theorem Extreme.endpoint {Z a b x} (h : Extreme Z x) (e : Rib Z a b)
    (hx : x ∈ segment ℝ a b) : x = a ∨ x = b := by
  obtain ⟨r,s,hr,hs,eq,ex⟩ := hx
  rcases hr.eq_or_lt with h₁|h₁
  · right; rw [← ex,← h₁,show s=1 by linarith,zero_smul,one_smul,zero_add]
  rcases hs.eq_or_lt with h₂|h₂
  · left; rw [← ex,← h₂,show r=1 by linarith,zero_smul,one_smul,add_zero]
  exact False.elim (h.not_between e ⟨r,s,h₁,h₂,eq,ex⟩)

/-- Orient the edges by a fixed strict order. Give the open edge to its initial vertex. -/
def arm (Z : Set P) (a : P) : Set P :=
  {x | x = a ∨ ∃ b, Rib Z a b ∧ WellOrderingRel a b ∧ x ∈ openSegment ℝ a b}

theorem arm_contains (Z : Set P) (a : P) : a ∈ arm Z a := Or.inl rfl

theorem arm_disjoint {Z a b x} (ha : Extreme Z a) (hb : Extreme Z b)
    (h : x ∈ arm Z a) (k : x ∈ arm Z b) : a = b := by
  rcases h with rfl|⟨u,eu,lu,xu⟩
  · rcases k with h|⟨v,ev,_,xv⟩
    · exact h
    · exact False.elim (ha.not_between ev xv)
  rcases k with rfl|⟨v,ev,lv,xv⟩
  · exact False.elim (hb.not_between eu xu)
  have cap := ev.supp.capture eu.supp.1 eu.supp.2.1 xu (openSegment_subset_segment _ _ _ xv)
  rcases ha.endpoint ev cap.1 with h|rfl
  · exact h
  rcases eu.last.endpoint ev cap.2 with rfl|h
  · exact False.elim (asymm lu lv)
  · exact False.elim (eu.ne h.symm)

theorem arm_sub {Z a} (ha : Extreme Z a) : arm Z a ⊆ skeleton Z := by
  rintro _ (rfl|⟨b,e,_,hx⟩)
  · exact Or.inl ha
  exact Or.inr ⟨_,_,e,openSegment_subset_segment _ _ _ hx⟩

theorem arm_connected (Z : Set P) (a : P) : IsPreconnected (arm Z a) := by
  apply isPreconnected_of_forall a
  rintro x (rfl|⟨b,e,l,hx⟩)
  · exact ⟨{x},singleton_subset_iff.mpr (arm_contains Z x),rfl,rfl,isPreconnected_singleton⟩
  let S := openSegment ℝ a b
  refine ⟨insert a S,insert_subset (arm_contains Z _) (fun z hz => Or.inr ⟨b,e,l,hz⟩),
    mem_insert _ _,mem_insert_of_mem _ hx,?_⟩
  exact (convex_openSegment (𝕜:=ℝ) a b).isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset (segment_subset_closure_openSegment (left_mem_segment ..)) subset_closure)

theorem arm_contact {Z a b} (e : Rib Z a b) (l : WellOrderingRel a b) :
    b ∈ closure (arm Z a) := by
  apply closure_mono (s:=openSegment ℝ a b) (fun _ hx => Or.inr ⟨b,e,l,hx⟩)
  exact segment_subset_closure_openSegment (right_mem_segment ..)

theorem touching_union {X Y : Set P} (hx : IsPreconnected X) (hy : IsPreconnected Y)
    {p : P} (hp : p ∈ closure X) (hq : p ∈ Y) : IsPreconnected (X ∪ Y) := by
  have k := hx.subset_closure (subset_insert p X) (insert_subset hp subset_closure)
  simpa [insert_union,hq] using k.union p (mem_insert _ _) hq hy

theorem arm_union {Z a b} (e : Rib Z a b) : IsPreconnected (arm Z a ∪ arm Z b) := by
  rcases trichotomous_of WellOrderingRel a b with l|h|l
  · exact touching_union (arm_connected _ _) (arm_connected _ _) (arm_contact e l) (arm_contains _ _)
  · exact False.elim (e.ne h)
  rw [union_comm]
  exact touching_union (arm_connected _ _) (arm_connected _ _) (arm_contact e.symm l) (arm_contains _ _)

/-- The convex hull of all endpoint sums for a generator list. -/
def sums : List V → List V
  | [] => [0]
  | g::gs => sums gs ++ (sums gs).map (g+·)

def model (G : List V) : Set P := convexHull ℝ (pt '' {v | v ∈ sums G})

def Witness (G : List V) (a b n : V) : Prop :=
  a ∈ sums G ∧ b ∈ sums G ∧ dot n a = dot n b ∧
  ∀ x ∈ sums G, dot n x ≤ dot n a ∧ (dot n x = dot n a → x = a ∨ x = b)

instance (G a b n) : Decidable (Witness G a b n) := by unfold Witness; infer_instance

theorem Witness.support {G a b n} (w : Witness G a b n) : Exposes (model G) (pt a) (pt b) := by
  obtain ⟨ha,hb,he,h⟩ := w
  refine ⟨subset_convexHull ℝ _ ⟨a,ha,rfl⟩,subset_convexHull ℝ _ ⟨b,hb,rfl⟩,pt n,
    by simp [he],?_⟩
  let A := lin (pt n) (pt a)
  let S := {x | lin (pt n) x ≤ A ∧ (lin (pt n) x = A → x ∈ segment ℝ (pt a) (pt b))}
  have hc : Convex ℝ S := by
    rintro x ⟨ux,vx⟩ y ⟨uy,vy⟩ r s hr hs eq
    change lin (pt n) _ ≤ A ∧ (lin (pt n) _ = A → _)
    rw [lin_mix]
    have p := mul_le_mul_of_nonneg_left ux hr
    have q := mul_le_mul_of_nonneg_left uy hs
    have ee : r*A+s*A=A := by rw [← add_mul,eq,one_mul]
    refine ⟨by linarith,fun hxy => ?_⟩
    rcases hr.eq_or_lt with r0|rp
    · rw [← r0, show s=1 by linarith,zero_smul,one_smul,zero_add]
      apply vy; rw [← r0, show s=1 by linarith,zero_mul,one_mul,zero_add] at hxy; exact hxy
    rcases hs.eq_or_lt with s0|sp
    · rw [← s0, show r=1 by linarith,zero_smul,one_smul,add_zero]
      apply vx; rw [← s0, show r=1 by linarith,zero_mul,one_mul,add_zero] at hxy; exact hxy
    have rx : lin (pt n) x = A := by
      by_contra! hn
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne ux hn) rp]
    have ry : lin (pt n) y = A := by
      by_contra! hn
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne uy hn) sp]
    exact convex_segment (pt a) (pt b) (vx rx) (vy ry) hr hs eq
  have init : pt '' {v | v ∈ sums G} ⊆ S := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,d⟩ := h v hv
    simp only [S,mem_setOf_eq,A,lin_cast,Int.cast_le,Int.cast_inj]
    refine ⟨u,fun ee => ?_⟩
    rcases d ee with rfl|rfl
    · exact left_mem_segment ..
    · exact right_mem_segment ..
  exact fun _ hx => convexHull_min init hc hx

end Fedorov
