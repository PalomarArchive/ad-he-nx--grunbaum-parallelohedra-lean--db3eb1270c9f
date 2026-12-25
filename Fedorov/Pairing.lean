module

public import Fedorov.Planes

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Pairing whole faces by arbitrary real translations. A label specifies the pair
and the side in that pair. Each side must be nonempty and connected. -/
noncomputable section
namespace Fedorov
open Set Topology

def part {J : Type} (S : Set P) (color : Set P → J × Bool) (k : J × Bool) : Set P :=
  {x | ∃ A ∈ Faces S, color A = k ∧ x ∈ A}

structure Pairing (S : Set P) (J : Type) where
  color : Set P → J × Bool
  delta : J → P
  connected : ∀ k, IsConnected (part S color k)
  paired : ∀ j, (fun x => delta j + x) '' part S color (j,false) = part S color (j,true)

theorem Flat.slide {n : P} {d : ℝ} {A : Set P} (h : Flat (Fedorov.plane n d) A) (hn : n ≠ 0) (v : P) :
    Flat (Fedorov.plane n (d + lin n v)) ((fun x => v+x) '' A) := by
  let T := Homeomorph.addLeft v
  have move : ∀ x ∈ Fedorov.plane n d, v+x ∈ Fedorov.plane n (d+lin n v) := by
    intro x hx
    change lin n x = d at hx
    change lin n (v+x) = d + lin n v
    rw [lin_add,hx,add_comm]
  refine ⟨⟨_,_,hn,rfl⟩,h.ne.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact move _ (h.sub hx)
  · change T '' A ⊆ closure (inside (Fedorov.plane n (d+lin n v)) (T '' A))
    apply (image_mono (f:=T) h.dense).trans
    rw [T.image_closure]
    apply closure_mono
    rintro _ ⟨x,⟨xh,U,ho,hu,hs⟩,rfl⟩
    refine ⟨move _ xh,T '' U,T.isOpenMap _ ho,⟨x,hu,rfl⟩,?_⟩
    rintro _ ⟨⟨y,hy,rfl⟩,yh⟩
    change lin n (v+y) = _ at yh
    rw [lin_add,add_comm] at yh
    exact ⟨y,hs ⟨hy,add_right_cancel yh⟩,rfl⟩

theorem shift_unique {A : Set P} (ha : IsCompact A) (hne : A.Nonempty) {u v : P}
    (h : (fun x => u+x) '' A ⊆ (fun x => v+x) '' A) : u = v := by
  obtain ⟨x,hx,hm⟩ := ha.exists_isMaxOn hne (lin_cont (u-v)).continuousOn
  obtain ⟨y,hy,he⟩ := h ⟨x,hx,rfl⟩
  change v + y = u + x at he
  have eq : y = (u-v) + x := by rw [sub_add_eq_add_sub,← he]; abel
  have hle : lin (u-v) y ≤ lin (u-v) x := hm hy
  rw [eq,lin_add] at hle
  by_contra hn
  linarith [lin_pos (sub_ne_zero.mpr hn)]

theorem pair_inverse {A B : Set P} {u : P} (h : (fun x => u+x) '' A = B) :
    (fun x => -u+x) '' B = A := by
  rw [← h,Set.image_image]
  simp

/-- A translated constituent cannot be split among several target face planes. -/
theorem patch_containment {ι : Type} [Fintype ι] {A H : ι → Set P} {S : Set P}
    (atlas : Atlas Finset.univ A H S) {J : Type} {color : Set P → J × Bool}
    {k l} (sep : k ≠ l) {u : P} (tr : (fun x => u+x) '' part S color k = part S color l)
    {i} (ci : color (A i) = k) {n d} (hn : n ≠ 0) (eq : H i = plane n d) :
    ∃ j, i ≠ j ∧ color (A j) = l ∧ plane n (d+lin n u) = H j ∧
      (fun x => u+x) '' A i ⊆ A j := by
  classical
  let D := Finset.univ.filter (fun j => color (A j) = l)
  have f : Flat (plane n d) (A i) := eq ▸ atlas.flat i (Finset.mem_univ _)
  have sub : (fun x => u+x) '' A i ⊆ ⋃ j ∈ D, A j := by
    rintro _ ⟨x,hx,rfl⟩
    have mem : A i ∈ Faces S := by rw [atlas.faces]; exact ⟨i,Finset.mem_univ _,rfl⟩
    have ht : u+x ∈ part S color l := by
      rw [← tr]; exact ⟨x,⟨_,mem,ci,hx⟩,rfl⟩
    obtain ⟨B,hB,hc,hx'⟩ := ht
    rw [atlas.faces] at hB
    obtain ⟨j,hj,rfl⟩ := hB
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hc⟩,hx'⟩
  obtain ⟨j,hj,he,hs⟩ := flat_cover
    (fun r _ => atlas.flat r (Finset.mem_univ _))
    (fun r _ => atlas.closed r (Finset.mem_univ _))
    (fun r _ s _ => atlas.distinct r (Finset.mem_univ _) s (Finset.mem_univ _))
    (f.slide hn u) sub
  have cj := (Finset.mem_filter.mp hj).2
  exact ⟨j,fun e => sep (ci.symm.trans ((congrArg (color ∘ A) e).trans cj)),cj,he,hs⟩

theorem Atlas.pointwise_pairing {ι : Type} [Fintype ι] [Nonempty ι] {S : Set P}
    {A H : ι × Bool → Set P} (atlas : Atlas Finset.univ A H S)
    (conn : ∀ t, IsConnected (A t)) {u : ι → P}
    (pair : ∀ i, (fun x => u i+x) '' A (i,false) = A (i,true)) :
    Nonempty (Pairing S ι) := by
  have inj : Function.Injective A := fun _ _ he =>
    atlas.inj (Finset.mem_univ _) (Finset.mem_univ _) he
  let c := Function.invFun A
  have eq (i) : part S c i = A i := by
    ext x
    constructor
    · rintro ⟨B,hB,hc,hx⟩
      rw [atlas.faces] at hB
      obtain ⟨j,_,rfl⟩ := hB
      have e : j = i := ((Function.leftInverse_invFun inj) j).symm.trans hc
      exact e ▸ hx
    · intro hx
      exact ⟨A i,by rw [atlas.faces]; exact ⟨i,Finset.mem_univ _,rfl⟩,
        Function.leftInverse_invFun inj i,hx⟩
  exact ⟨c,u,fun i => by rw [eq]; exact conn _,fun i => by rw [eq,eq]; exact pair i⟩

end Fedorov
