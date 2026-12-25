module

public import Fedorov.NeighborCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Positive-area contacts of the triangular tile. Area contact means the
intersection contains a planar piece with nonempty relative interior. -/
noncomputable section
namespace Fedorov
open Set Topology

def AreaContact (L : V → Prop) (K : Set P) (l : V) :=
  L l ∧ l ≠ 0 ∧ ∃ A H, Flat H A ∧ A ⊆ K ∩ translate l K

namespace Block

theorem shift_pull {l : V} (hl : lattice l) (x : P) :
    E (x-pt l) = E x-pt l := by
  have eq := warp_shift smallD (periodic l hl) (x-pt l)
  rw [add_sub_cancel] at eq
  exact (sub_eq_iff_eq_add'.mpr eq).symm

theorem meet_front {l : V} (hl : lattice l) (hn : l ≠ 0) :
    U ∩ translate l U ⊆ frontier U := by
  rintro x ⟨⟨y,hy,rfl⟩,⟨z,hz,ez⟩⟩
  have eq : z = y-pt l := E.injective (ez.trans (shift_pull hl y).symm)
  subst z
  have hf : y ∈ frontier K := by
    rw [front]
    exact contacts.meet hl hn hy hz
  rw [U,← E.image_frontier]
  exact ⟨_,hf,rfl⟩

theorem meeting_bag {l : V} {W : Set P} {i j : Id} {J} (h : Flat J W)
    (hl : lattice l) (wi : W ⊆ A i) (wj : ∀ x ∈ W, x-pt l ∈ A j) :
    (t i).bag = shift l (t j).bag := by
  suffices (t i).bag ⊆ shift l (t j).bag by
    apply Finset.eq_of_subset_of_card_le this
    rw [shift_card,size _ (included i),size _ (included j)]
  intro v hv
  by_contra hn
  obtain ⟨k,ik,sub⟩ := other_side i v hv
  have wk : W ⊆ A k := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := wi hx
    obtain ⟨z,hz,ez⟩ := wj _ hx
    have eq : z = y-pt l := E.injective (ez.trans (shift_pull hl y).symm)
    subst z
    have both := region_inter hy (region_shift.mpr hz)
    refine ⟨y,region_mono (Finset.Subset.trans ?_ sub) both,rfl⟩
    intro a ha
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hb),ha⟩
  exact ik (distinct ((h.unique (flat i).plane (wi.trans (flat i).sub)).symm.trans
    (h.unique (flat k).plane (wk.trans (flat k).sub))))

theorem min_shift {l : V} {i j : Id} (he : (t i).bag = shift l (t j).bag) :
    low i-low j = l := by
  have le : low i ≤ l + low j := by
    apply (lowest i).2
    rw [he]
    exact Finset.mem_image.mpr ⟨_,(lowest j).1,rfl⟩
  have hi := (lowest i).1
  rw [he,mem_shift] at hi
  have h := (lowest j).2 _ hi
  ext <;> simp only [Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at le h ⊢ <;> omega

theorem contacts_exact (l : V) : AreaContact lattice U l ↔ l ∈ shifts := by
  have locate {W : Set P} {J} (h : Flat J W) {v} (hl : lattice v) (hn : v ≠ 0)
      (sub : W ⊆ U ∩ translate v U) : ∃ i, W ⊆ A i := by
    obtain ⟨i,_,_,wi⟩ := flat_cover atlas.flat atlas.closed atlas.distinct h
      ((sub.trans (meet_front hl hn)).trans atlas.cover.subset)
    exact ⟨i,wi⟩
  constructor
  · rintro ⟨hl,hn,W,J,h,sub⟩
    obtain ⟨i,wi⟩ := locate h hl hn sub
    obtain ⟨n,d,nn,rfl⟩ := h.plane
    have neg : lattice (-l) := by simpa using cover.sub _ _ cover.zero hl
    have sh : (fun x => -pt l + x) '' W ⊆ U ∩ translate (-l) U := by
      rintro _ ⟨x,hx,rfl⟩
      have hh : x-pt l ∈ U := (sub hx).2
      refine ⟨by simpa [sub_eq_neg_add] using hh,?_⟩
      change -pt l + x - pt (-l) ∈ U
      rw [show pt (-l) = -pt l by simp [pt],add_sub_cancel_left]
      exact (sub hx).1
    obtain ⟨j,wj⟩ := locate (h.slide nn (-pt l)) neg (neg_ne_zero.mpr hn) sh
    have he := meeting_bag h hl wi (j:=j) (fun x hx =>
      wj ⟨x,hx,(sub_eq_neg_add _ _).symm⟩)
    have eq := min_shift he
    have test := shifted_bag i j
    rw [eq] at test
    exact test hl hn he
  · intro hm
    obtain ⟨hl,hn,i,j,he⟩ := known_shifts l hm
    refine ⟨hl,hn,A i,H i,flat i,?_⟩
    intro x hx
    have sub : A i ⊆ U := by
      have h : A i ∈ Faces (frontier U) := by rw [faces]; exact ⟨i,rfl⟩
      exact h.1.trans ((solid_compact chain).image E.continuous).isClosed.frontier_subset
    refine ⟨sub hx,?_⟩
    obtain ⟨y,hy,rfl⟩ := hx
    rw [he] at hy
    refine ⟨y-pt l,?_,shift_pull hl y⟩
    apply (solid_compact chain).isClosed.frontier_subset
    change y-pt l ∈ frontier K
    rw [front]
    exact carrier_sub (included j) (region_shift.mp hy)

def positive : Finset V := shifts.toFinset.filter (fun v => 0 < v.1)

theorem five_neighbors : positive.card = 5 ∧
    ∀ l, AreaContact lattice U l ↔ l ∈ positive ∨ -l ∈ positive := by
  refine ⟨by decide +kernel,?_⟩
  have list : ∀ v ∈ shifts, v ∈ positive ∨ -v ∈ positive := by decide +kernel
  have neg : ∀ v ∈ positive, -v ∈ shifts := by decide +kernel
  intro l
  rw [contacts_exact]
  refine ⟨list _,?_⟩
  rintro (h|h)
  · exact List.mem_toFinset.mp (Finset.mem_filter.mp h).1
  simpa using neg _ h

end Block
end Fedorov
