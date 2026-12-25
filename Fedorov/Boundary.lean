module

public import Fedorov.Polygons

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Geometric corners are points incident with three or more faces. In this example
every nonsingleton pairwise intersection is one entire straight edge. -/
noncomputable section
namespace Fedorov
open Set Topology

def Corners (S : Set P) : Set P :=
  {x | ∃ A ∈ Faces S, ∃ B ∈ Faces S, ∃ C ∈ Faces S,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C}

def Edges (S : Set P) : Set (Set P) :=
  {E | E.Nontrivial ∧ ∃ A ∈ Faces S, ∃ B ∈ Faces S, A ≠ B ∧ E = A ∩ B}

def StraightEdges (S : Set P) : Prop :=
  ∀ E ∈ Edges S, ∃ a b : P, a ≠ b ∧ E = segment ℝ a b ∧ E ∩ Corners S = {a,b}

namespace Integer
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def verts (i : Id) : Bag := (parts i).toFinset.biUnion id
def common (i j : Id) := verts i ∩ verts j
def corners : Bag := (surface.toFinset.biUnion id).erase (1,1,1)

theorem vertex_face {v i} : pt v ∈ face i ↔ v ∈ verts i := by
  simp [face,carrier,vertex_iff,verts]

theorem face_in_region {i : Id} {x} (hx : x ∈ face i) : x ∈ region (verts i) := by
  obtain ⟨t,ht,hx⟩ := hx
  exact region_mono (fun _ hv => Finset.mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hv⟩) hx

theorem triple_check : ∀ i j k : Id, i ≠ j → i ≠ k → j ≠ k →
    (common i j ∩ verts k).card ≤ 1 ∧ common i j ∩ verts k ⊆ corners := by decide +kernel

theorem every_corner : ∀ v ∈ corners, ∃ i j k : Id, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    v ∈ verts i ∧ v ∈ verts j ∧ v ∈ verts k := by decide +kernel

theorem vertices : Corners (frontier K) = pt '' ↑corners := by
  unfold Corners
  rw [face_set]
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,ij,ik,jk,xi,xj,xk⟩
    obtain ⟨hc,hs⟩ := triple_check i j k (mt (congrArg face) ij)
      (mt (congrArg face) ik) (mt (congrArg face) jk)
    obtain ⟨v,hv,he⟩ := vertex_of_one
      (region_inter (region_inter (face_in_region xi) (face_in_region xj)) (face_in_region xk)) hc
    exact ⟨v,hs hv,he.symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,j,k,ij,ik,jk,vi,vj,vk⟩ := every_corner v hv
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,face_inj.ne ij,face_inj.ne ik,face_inj.ne jk,
      vertex_face.mpr vi,vertex_face.mpr vj,vertex_face.mpr vk⟩

theorem vertex_count : corners.card = 14 := by decide +kernel

def pairs : Finset (Id × Id) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ 1 < (common p.1 p.2).card
def ridge (p : Id × Id) := face p.1 ∩ face p.2

theorem pair_count : pairs.card = 25 := by decide +kernel

theorem common_iff {p v} : pt v ∈ ridge p ↔ v ∈ common p.1 p.2 := by
  simp [ridge,common,vertex_face]

theorem ridge_sub (p) : ridge p ⊆ region (common p.1 p.2) :=
  fun _ h => region_inter (face_in_region h.1) (face_in_region h.2)

theorem ridge_nontrivial {p} : (ridge p).Nontrivial ↔ 1 < (common p.1 p.2).card := by
  constructor
  · intro hn
    by_contra! h
    apply Set.Subsingleton.not_nontrivial _ hn
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := vertex_of_one (ridge_sub p hx) h
    obtain ⟨b,hb,rfl⟩ := vertex_of_one (ridge_sub p hy) h
    exact congrArg pt (Finset.card_le_one_iff.mp h ha hb)
  · intro h
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
    exact ⟨pt a,common_iff.mpr ha,pt b,common_iff.mpr hb,pt_inj.ne ab⟩

theorem edge_set : Edges (frontier K) = ridge '' ↑pairs := by
  unfold Edges
  rw [face_set]
  ext E
  constructor
  · rintro ⟨hn,_,⟨i,rfl⟩,_,⟨j,rfl⟩,ne,rfl⟩
    rcases lt_or_gt_of_ne (mt (congrArg face) ne) with h|h
    · exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ridge_nontrivial.mp hn⟩,rfl⟩
    · rw [inter_comm] at hn
      exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ridge_nontrivial.mp hn⟩,inter_comm _ _⟩
  · rintro ⟨⟨i,j⟩,hp,rfl⟩
    obtain ⟨_,hlt,hc⟩ := Finset.mem_filter.mp hp
    exact ⟨ridge_nontrivial.mpr hc,_,⟨i,rfl⟩,_,⟨j,rfl⟩,face_inj.ne hlt.ne,rfl⟩

theorem ridge_inj : InjOn ridge ↑pairs := by
  rintro ⟨i,j⟩ hp ⟨k,l⟩ hq e
  have eq : common i j = common k l := by
    ext v
    exact (common_iff (p:=(i,j))).symm.trans (by rw [e]; exact common_iff)
  obtain ⟨_,(ij : i < j),hc⟩ := Finset.mem_filter.mp hp
  have kl : k < l := (Finset.mem_filter.mp hq).2.1
  have claim (r : Id) (sub : common i j ⊆ verts r) : i = r ∨ j = r := by
    by_contra! hn
    have he := (triple_check i j r ij.ne hn.1 hn.2).1
    rw [Finset.inter_eq_left.mpr sub] at he
    exact (not_le_of_gt hc) he
  have a := claim k (by rw [eq]; exact Finset.inter_subset_left)
  have b := claim l (by rw [eq]; exact Finset.inter_subset_right)
  rcases a with rfl|rfl <;> rcases b with b|b
  · exact False.elim (kl.ne b)
  · rw [← b]
  · exact False.elim (lt_asymm ij (b.symm ▸ kl))
  · exact False.elim (kl.ne b)

theorem edge_count : (Edges (frontier K)).ncard = 25 := by
  rw [edge_set,Set.InjOn.ncard_image ridge_inj,Set.ncard_coe_finset,pair_count]

def onSide (i : Id) (a b : V) := ∃ s ∈ parts i, a ∈ s ∧ b ∈ s
instance (i a b) : Decidable (onSide i a b) := by unfold onSide; infer_instance

theorem side_segment {i a b} (h : onSide i a b) : segment ℝ (pt a) (pt b) ⊆ face i := by
  obtain ⟨t,ht,at',bt⟩ := h
  exact ((region_convex (regular t (part_sub i t ht))).segment_subset
    (vertex_mem at') (vertex_mem bt)).trans (carrier_sub ht)

abbrev far : V := (2,2,2)

set_option synthInstance.maxSize 4096 in
theorem segments_check : ∀ p ∈ pairs, ∃ a ∈ common p.1 p.2, ∃ b ∈ common p.1 p.2,
    a ≠ b ∧ common p.1 p.2 ∩ corners = {a,b} ∧
    ((common p.1 p.2 = {a,b} ∧ onSide p.1 a b ∧ onSide p.2 a b) ∨
     (a = v0 ∧ b = far ∧ common p.1 p.2 = {v0,v3,far} ∧
      onSide p.1 v0 v3 ∧ onSide p.2 v0 v3 ∧ onSide p.1 v3 far ∧ onSide p.2 v3 far)) := by
  decide +kernel

theorem midway : pt v3 ∈ segment ℝ (pt v0) (pt far) := by
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  ext <;> norm_num [pt,v0,v3,far]

theorem subdivide : segment ℝ (pt v0) (pt far) ⊆
    segment ℝ (pt v0) (pt v3) ∪ segment ℝ (pt v3) (pt far) := by
  rintro x ⟨a,b,ha,hb,e,rfl⟩
  rcases le_total b (1/2) with h|h
  · left
    refine ⟨1-2*b,2*b,by linarith,by linarith,by ring,?_⟩
    ext <;> norm_num [pt,v0,v3,far] <;> ring
  · right
    refine ⟨2-2*b,2*b-1,by linarith,by linarith,by ring,?_⟩
    ext <;> norm_num [pt,v0,v3,far] <;> ring

theorem straight : StraightEdges (frontier K) := by
  intro E he
  rw [edge_set] at he
  obtain ⟨p,hp,rfl⟩ := he
  obtain ⟨a,_,b,_,ab,ends,how⟩ := segments_check p hp
  refine ⟨pt a,pt b,pt_inj.ne ab,Subset.antisymm ?_ ?_,?_⟩
  · have allv : ∀ v ∈ common p.1 p.2, pt v ∈ segment ℝ (pt a) (pt b) := by
      intro v hv
      rcases how with ⟨e,_⟩|⟨rfl,rfl,e,_⟩
      · rw [e] at hv; simp at hv
        rcases hv with rfl|rfl
        · exact left_mem_segment ..
        · exact right_mem_segment ..
      · rw [e] at hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl|rfl
        · exact left_mem_segment ..
        · exact midway
        · exact right_mem_segment ..
    intro x hx
    obtain ⟨hw,he⟩ := reconstruct (ridge_sub p hx)
    rw [← he]
    exact (convex_segment _ _).sum_mem (fun v _ => hw.nn v) hw.one allv
  · rcases how with ⟨_,hi,hj⟩|⟨rfl,rfl,_,a1,a2,b1,b2⟩
    · exact subset_inter (side_segment hi) (side_segment hj)
    exact subdivide.trans (union_subset (subset_inter (side_segment a1) (side_segment a2))
      (subset_inter (side_segment b1) (side_segment b2)))
  · rw [vertices]
    have eq : ridge p ∩ pt '' ↑corners = pt '' ↑(common p.1 p.2 ∩ corners : Bag) := by
      ext x
      constructor
      · rintro ⟨hx,v,hv,rfl⟩
        exact ⟨v,Finset.mem_inter.mpr ⟨common_iff.mp hx,hv⟩,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
        exact ⟨common_iff.mpr h₁,v,h₂,rfl⟩
    rw [eq,ends]; simp [Set.image_insert_eq]

end Integer
end Fedorov
