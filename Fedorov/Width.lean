module

public import Fedorov.Topology
public import Fedorov.Cube

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A connected subset of the geometric one-skeleton has an interval of bag times,
counting just the grid vertices that belong to the subset. -/
noncomputable section
namespace Fedorov
open Set Topology

theorem vertex_iff {v : V} {s : Bag} : pt v ∈ region s ↔ v ∈ s := by
  refine ⟨?_,vertex_mem⟩
  intro h
  obtain ⟨w,hw⟩ := exists_pos (pt v)
  have he : w ∈ ({v} : Bag) := mem_of_pos (vertex_mem (Finset.mem_singleton_self v)) hw
  rw [← Finset.mem_singleton.mp he]
  exact mem_of_pos h hw

theorem vertex_of_one {x : P} {e : Bag} (h : x ∈ region e) (hc : e.card ≤ 1) :
    ∃ v ∈ e, x = pt v := by
  obtain ⟨v,hv⟩ := exists_pos x
  have he := mem_of_pos h hv
  have eq := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he) (by simpa)
  rw [← eq, singleton_region] at h
  exact ⟨v,he,h⟩

def bagAt (B : List Bag) (i : ℕ) : Bag := B[i]?.getD ∅

theorem at_bound {B : List Bag} {i : ℕ} {v} (h : v ∈ bagAt B i) : i < B.length := by
  by_contra! e
  simp [bagAt,List.getElem?_eq_none e] at h

structure Narrow (B : List Bag) : Prop where
  size : ∀ t ∈ B, t.card ≤ 4
  run : ∀ i ∈ List.range B.length, ∀ j ∈ List.range B.length, ∀ k ∈ List.range B.length,
    i ≤ j → j ≤ k → bagAt B i ∩ bagAt B k ⊆ bagAt B j

theorem Narrow.between {B} (h : Narrow B) {i j k v} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (hi : v ∈ bagAt B i) (hk : v ∈ bagAt B k) : v ∈ bagAt B j :=
  h.run i (List.mem_range.mpr (at_bound hi)) j (List.mem_range.mpr (h₂.trans_lt (at_bound hk)))
    k (List.mem_range.mpr (at_bound hk)) h₁ h₂ (Finset.mem_inter.mpr ⟨hi,hk⟩)

theorem at_mem {B : List Bag} {i : ℕ} (h : i < B.length) : bagAt B i ∈ B := by
  simp [bagAt,List.getElem?_eq_getElem h]

theorem time_of_mem {B : List Bag} {t} (ht : t ∈ B) : ∃ i, bagAt B i = t := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ht
  exact ⟨i,by simp [bagAt,List.getElem?_eq_getElem hi,e]⟩

def wires (B : List Bag) : Finset Bag :=
  B.toFinset.biUnion fun t => t.powerset.filter fun e => e.card ≤ 2

theorem wire_iff {B : List Bag} {e : Bag} :
    e ∈ wires B ↔ ∃ t ∈ B, e ⊆ t ∧ e.card ≤ 2 := by simp [wires]

def net (B : List Bag) := ⋃ e ∈ wires B, region e
def times (B : List Bag) (X : Set P) := {i | ∃ v ∈ bagAt B i, pt v ∈ X}

theorem time_exists {B : List Bag} {X : Set P} (sub : X ⊆ net B) {v : V} (hv : pt v ∈ X) :
    (times B X).Nonempty := by
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp (sub hv)
  obtain ⟨t,ht,eh,_⟩ := wire_iff.mp he
  obtain ⟨i,hi⟩ := time_of_mem ht
  exact ⟨i,v,hi.symm ▸ eh (vertex_iff.mp hx),hv⟩

private theorem meet_wires {e f : Bag} (he : e.card ≤ 2) (hf : f.card ≤ 2)
    (hn : e ≠ f) {x : P} (xe : x ∈ region e) (xf : x ∈ region f) :
    ∃ v, v ∈ e ∧ v ∈ f ∧ x = pt v := by
  have hc : (e ∩ f).card ≤ 1 := by
    by_contra! h
    exact hn ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (show e.card ≤ (e ∩ f).card by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  obtain ⟨v,hv,rfl⟩ := vertex_of_one (region_inter xe xf) hc
  exact ⟨v,(Finset.mem_inter.mp hv).1,(Finset.mem_inter.mp hv).2,rfl⟩

theorem times_interval {B : List Bag} (h : Narrow B) {X : Set P} (sub : X ⊆ net B)
    (conn : IsPreconnected X) : OrdConnected (times B X) := by
  classical
  constructor
  rintro i ⟨a,ai,ax⟩ k ⟨b,bk,bx⟩ j ⟨ij,jk⟩
  by_contra gap
  let early := fun v => ∃ r ≤ j, v ∈ bagAt B r
  let left := fun e : Bag => ∃ v ∈ e, pt v ∈ X ∧ early v
  let L := (wires B).filter left
  let R := (wires B).filter (fun e => ¬left e)
  let U := ⋃ e ∈ L, region e
  let W := ⋃ e ∈ R, region e
  have cover : X ⊆ U ∪ W := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_iUnion₂.mp (sub hx)
    by_cases hel : left e
    · exact Or.inl (mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hel⟩,xe⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hel⟩,xe⟩)
  have sing {v : V} {r : ℕ} (hv : v ∈ bagAt B r) : {v} ∈ wires B :=
    wire_iff.mpr ⟨_,at_mem (at_bound hv),Finset.singleton_subset_iff.mpr hv,by simp⟩
  have ha : pt a ∈ U := by
    have la : left {a} := ⟨a,by simp,ax,i,ij,ai⟩
    exact mem_iUnion₂.mpr ⟨{a},Finset.mem_filter.mpr ⟨sing ai,la⟩,vertex_mem (by simp)⟩
  have hb : pt b ∈ W := by
    have rb : ¬left {b} := by
      rintro ⟨v,hv,_,r,rj,rv⟩
      rw [Finset.mem_singleton.mp hv] at rv
      exact gap ⟨b,h.between rj jk rv bk,bx⟩
    exact mem_iUnion₂.mpr ⟨{b},Finset.mem_filter.mpr ⟨sing bk,rb⟩,vertex_mem (by simp)⟩
  obtain ⟨x,hx,xl,xr⟩ := isPreconnected_closed_iff.mp conn U W
    (isClosed_biUnion_finset (fun e _ => closed_region e))
    (isClosed_biUnion_finset (fun e _ => closed_region e)) cover ⟨_,ax,ha⟩ ⟨_,bx,hb⟩
  obtain ⟨e,he,xe⟩ := mem_iUnion₂.mp xl
  obtain ⟨f,hf,xf⟩ := mem_iUnion₂.mp xr
  obtain ⟨hem,le⟩ := Finset.mem_filter.mp he
  obtain ⟨hfm,nf⟩ := Finset.mem_filter.mp hf
  obtain ⟨t,ht,et,ce⟩ := wire_iff.mp hem
  obtain ⟨_,_,_,cf⟩ := wire_iff.mp hfm
  obtain ⟨v,ve,vf,rfl⟩ := meet_wires ce cf (fun eq => nf (eq ▸ le)) xe xf
  obtain ⟨m,hm⟩ := time_of_mem ht
  rw [← hm] at et
  rcases le_total m j with mj|jm
  · exact nf ⟨v,vf,hx,m,mj,et ve⟩
  obtain ⟨w,we,wx,r,rj,wr⟩ := le
  exact gap ⟨w,h.between rj jm wr (et we),wx⟩

theorem intervals_meet {B : List Bag} {X Y : Set P}
    (xs : X ⊆ net B) (ys : Y ⊆ net B) (conn : IsPreconnected (X ∪ Y))
    (xn : (times B X).Nonempty) (yn : (times B Y).Nonempty) :
    (times B X ∩ times B Y).Nonempty := by
  classical
  let tag := fun e : Bag => ∃ v ∈ e, pt v ∈ X
  let L := (wires B).filter tag
  let R := (wires B).filter (fun e => ¬tag e)
  let U := ⋃ e ∈ L, region e
  let W := ⋃ e ∈ R, region e
  have cover : X ∪ Y ⊆ U ∪ W := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_iUnion₂.mp ((union_subset xs ys) hx)
    by_cases hel : tag e
    · exact Or.inl (mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hel⟩,xe⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hel⟩,xe⟩)
  by_contra hn
  obtain ⟨i,a,ai,ax⟩ := xn
  obtain ⟨k,b,bk,bx⟩ := yn
  have sing {v : V} {r : ℕ} (hv : v ∈ bagAt B r) : {v} ∈ wires B :=
    wire_iff.mpr ⟨_,at_mem (at_bound hv),Finset.singleton_subset_iff.mpr hv,by simp⟩
  have ha : pt a ∈ U :=
    mem_iUnion₂.mpr ⟨{a},Finset.mem_filter.mpr ⟨sing ai,⟨a,by simp,ax⟩⟩,vertex_mem (by simp)⟩
  have hb : pt b ∈ W := by
    have rb : ¬tag {b} := by
      rintro ⟨v,hv,vx⟩
      rw [Finset.mem_singleton.mp hv] at vx
      exact hn ⟨k,⟨b,bk,vx⟩,b,bk,bx⟩
    exact mem_iUnion₂.mpr ⟨{b},Finset.mem_filter.mpr ⟨sing bk,rb⟩,vertex_mem (by simp)⟩
  obtain ⟨x,hx,xl,xr⟩ := isPreconnected_closed_iff.mp conn U W
    (isClosed_biUnion_finset (fun e _ => closed_region e))
    (isClosed_biUnion_finset (fun e _ => closed_region e)) cover
    ⟨_,Or.inl ax,ha⟩ ⟨_,Or.inr bx,hb⟩
  obtain ⟨e,he,xe⟩ := mem_iUnion₂.mp xl
  obtain ⟨f,hf,xf⟩ := mem_iUnion₂.mp xr
  obtain ⟨hem,le⟩ := Finset.mem_filter.mp he
  obtain ⟨hfm,nf⟩ := Finset.mem_filter.mp hf
  obtain ⟨t,ht,et,ce⟩ := wire_iff.mp hem
  obtain ⟨_,_,_,cf⟩ := wire_iff.mp hfm
  obtain ⟨v,ve,vf,rfl⟩ := meet_wires ce cf (fun eq => nf (eq ▸ le)) xe xf
  obtain ⟨m,hm⟩ := time_of_mem ht
  rw [← hm] at et
  rcases hx with vx|vy
  · exact nf ⟨v,vf,vx⟩
  obtain ⟨w,we,wx⟩ := le
  exact hn ⟨m,⟨w,et we,wx⟩,v,et ve,vy⟩

/-- The interval construction works for every graph carried by disjoint
connected sets in the grid, with adjacent sets having connected union. -/
theorem cluster_width {α : Type} {adj : α → α → Prop} {B : List Bag} (h : Narrow B) (A : α → Set P)
    (sub : ∀ a, A a ⊆ net B)
    (nz : ∀ a, ∃ v, pt v ∈ A a)
    (conn : ∀ a, IsPreconnected (A a))
    (join : ∀ a b, adj a b → IsPreconnected (A a ∪ A b))
    (sep : ∀ a b, ∀ x ∈ A a, x ∈ A b → a = b) : PathwidthLE adj 3 := by
  classical
  have nz' (a) : (times B (A a)).Nonempty := by
    obtain ⟨v,hv⟩ := nz a
    exact time_exists (sub a) hv
  refine ⟨B.length,fun a => times B (A a),nz',?_,
    fun a => times_interval h (sub a) (conn a),
    fun a b ab => intervals_meet (sub a) (sub b) (join a b ab) (nz' a) (nz' b),?_⟩
  · rintro a i ⟨v,hv,_⟩
    exact at_bound hv
  intro i s hs
  choose f hf hg using hs
  have hinj : ∀ a b (ha : a ∈ s) (hb : b ∈ s), f a ha = f b hb → a = b := by
    intro a b ha hb eq
    exact sep a b _ (hg a ha) (eq.symm ▸ hg b hb)
  have hc := Finset.card_le_card_of_injOn (fun a : {a // a ∈ s} => f a.1 a.2)
    (s:=Finset.univ) (t:=bagAt B i) (by intro a _; exact hf _ _)
    (by intro a _ b _ eq; exact Subtype.ext (hinj _ _ _ _ eq))
  simp only [Finset.card_univ,Fintype.card_coe] at hc
  rcases Nat.eq_zero_or_pos (bagAt B i).card with hi|hi
  · omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hi
  exact hc.trans (h.size _ (at_mem (at_bound hv)))

theorem no_cube {B : List Bag} (h : Narrow B) (A : Q → Set P)
    (sub : ∀ a, A a ⊆ net B)
    (nz : ∀ a, ∃ v, pt v ∈ A a)
    (conn : ∀ a, IsPreconnected (A a))
    (join : ∀ a b, cube a b → IsPreconnected (A a ∪ A b))
    (sep : ∀ a b, ∀ x ∈ A a, x ∈ A b → a = b) : False := by
  exact cube_pathwidth.2 (cluster_width h A sub nz conn join sep)

end Fedorov
