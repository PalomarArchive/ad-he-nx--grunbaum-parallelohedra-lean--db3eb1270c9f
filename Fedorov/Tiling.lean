module

public import Fedorov.Topology

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A transversal gives an honest tiling in real space. Boundary certificates describe
intersections with other translates. No generic-position assumption is used. -/
noncomputable section
namespace Fedorov
open Set Topology

def translate (l : V) (K : Set P) : Set P := {x | x - pt l ∈ K}

/-- An additive subgroup of the integer grid containing a positive multiple
of every grid vector. In particular it is discrete and has full rank. -/
def FullRank (L : V → Prop) : Prop :=
  L 0 ∧ (∀ a b, L a → L b → L (a-b)) ∧ ∃ n : ℕ, 0 < n ∧ ∀ v : V, L (n • v)

def Tiles (L : V → Prop) (K : Set P) : Prop :=
  (∀ x, ∃ l, L l ∧ x ∈ translate l K) ∧
  ∀ l m, L l → L m → l ≠ m → Disjoint (interior (translate l K)) (interior (translate m K))

def shift (l : V) (s : Bag) : Bag := s.image (fun v => l+v)

theorem mem_shift {v l : V} {s : Bag} : v ∈ shift l s ↔ v-l ∈ s := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    simpa using hw
  · intro h
    exact Finset.mem_image.mpr ⟨v-l,h,by simp⟩

@[simp] theorem shift_zero (s : Bag) : shift 0 s = s := by
  ext; simp [mem_shift]

theorem shift_cell (l : V) (t : Cell) :
    shift l t.bag = (Cell.mk (l+t.base) t.ord).bag := by
  simp [shift,Cell.bag,Cell.vert,add_assoc]

@[simp] theorem shift_card (l : V) (s : Bag) : (shift l s).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem region_shift {x : P} {l : V} {s : Bag} :
    x ∈ region (shift l s) ↔ x - pt l ∈ region s := by
  constructor
  · intro h v hv
    have := h (l+v) (by simpa [mem_shift])
    rw [← hat_shift _ l, add_sub_cancel]
    exact this
  · intro h v hv
    have := h (v-l) (mt mem_shift.mpr hv)
    rw [← hat_shift _ l, add_sub_cancel, add_sub_cancel] at this
    exact this

def solid (T : List Cell) := carrier (T.map Cell.bag)

theorem mem_trans {l : V} {T : List Cell} {x : P} :
    x ∈ translate l (solid T) ↔ ∃ t ∈ T, x ∈ region (shift l t.bag) := by
  simp [translate,solid,carrier,region_shift]

theorem mem_solid {T : List Cell} {x : P} :
    x ∈ solid T ↔ ∃ t ∈ T, x ∈ region t.bag := by
  simp [solid,carrier]

structure Cover (L : V → Prop) (T : List Cell) : Prop where
  zero : L 0
  sub : ∀ l m, L l → L m → L (l-m)
  orbit : ∀ c : Cell, ∃ u ∈ T, c.ord = u.ord ∧ L (c.base-u.base)

theorem Cover.cover {L T} (h : Cover L T) (x : P) : ∃ l, L l ∧ x ∈ translate l (solid T) := by
  obtain ⟨c,hc⟩ := exists_region x
  obtain ⟨u,hu,ho,hl⟩ := h.orbit c
  refine ⟨_,hl,mem_trans.mpr ⟨u,hu,?_⟩⟩
  rw [shift_cell, sub_add_cancel, ← ho]
  exact hc

/-- Only relative shifts aligning at least one pair of vertices need to be tested. -/
def Contacts (L : V → Prop) (T : List Cell) (F : List Bag) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ a ∈ t.bag, ∀ b ∈ u.bag,
    L (a-b) → a-b ≠ 0 → ∃ f ∈ F, t.bag ∩ shift (a-b) u.bag ⊆ f

def Exposed (L : V → Prop) (T : List Cell) (F : List Bag) : Prop :=
  ∀ f ∈ F, (∃ t ∈ T, f ⊆ t.bag) ∧
    ∃ l, L l ∧ l ≠ 0 ∧ ∃ u ∈ T, f ⊆ shift l u.bag

theorem Contacts.meet {L T F} (h : Contacts L T F) {l : V} (hl : L l) (hn : l ≠ 0)
    {x} (hx : x ∈ solid T) (hy : x ∈ translate l (solid T)) : x ∈ carrier F := by
  obtain ⟨t,ht,xt⟩ := mem_solid.mp hx
  obtain ⟨u,hu,xu⟩ := mem_trans.mp hy
  obtain ⟨a,ha⟩ := exists_pos x
  have hb := mem_shift.mp (mem_of_pos xu ha)
  have hc := h t ht u hu a (mem_of_pos xt ha) (a-l) hb
  rw [sub_sub_cancel] at hc
  obtain ⟨f,hf,hs⟩ := hc hl hn
  exact ⟨f,hf,region_mono hs (region_inter xt xu)⟩

theorem Contacts.away {L T F} (h : Contacts L T F) (size : ∀ f ∈ F, f.card < 4)
    {l : V} (hl : L l) (hn : l ≠ 0) {x} (hx : x ∈ solid T) :
    x ∉ interior (translate l (solid T)) := by
  obtain ⟨t,ht,xt⟩ := mem_solid.mp hx
  intro hi
  obtain ⟨y,hy,yt,hy'⟩ := mem_closure_iff.mp (dense_star t.reg t.nonempty xt)
    _ isOpen_interior hi
  obtain ⟨f,hf,yf⟩ := h.meet hl hn (mem_solid.mpr ⟨t,ht,yt⟩) (interior_subset hy)
  have hc := Finset.card_le_card (star_sub hy' yf)
  rw [Cell.card] at hc
  exact (size f hf).not_ge hc

theorem tiling {L T F} (c : Cover L T) (h : Contacts L T F) (size : ∀ f ∈ F, f.card < 4) :
    Tiles L (solid T) := by
  refine ⟨c.cover, fun l m hl hm hn => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  apply h.away size (c.sub m l hm hl) (sub_ne_zero.mpr hn.symm)
    (x:=x-pt l) (show x ∈ translate l (solid T) from interior_subset hx)
  let U := (fun z => z + pt l) ⁻¹' interior (translate m (solid T))
  have ho : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hu : U ⊆ translate (m-l) (solid T) := by
    intro z hz
    have hz' : z + pt l - pt m ∈ solid T := (show z + pt l ∈ translate m (solid T) from interior_subset hz)
    change z - pt (m-l) ∈ solid T
    rw [pt_sub, sub_sub_eq_add_sub]
    exact hz'
  exact interior_maximal hu ho (by simpa [U])

theorem boundary {L T F} (c : Cover L T) (h : Contacts L T F) (size : ∀ f ∈ F, f.card < 4)
    (ex : Exposed L T F) : frontier (solid T) = carrier F := by
  have cl : IsClosed (solid T) := closed_carrier _
  ext x
  rw [frontier, cl.closure_eq]
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨t,_,ht⟩ := mem_solid.mp hx
    obtain ⟨U,ho,hu,hh⟩ := support_nhd ht
    by_contra he
    apply hn
    refine interior_maximal (t:=U) ?_ ho hu
    intro y hy
    obtain ⟨l,hl,hyl⟩ := c.cover y
    by_cases hz : l = 0
    · simpa [translate,hz] using hyl
    obtain ⟨u,hu',yu⟩ := mem_trans.mp hyl
    exact False.elim (he (h.meet hl hz hx (mem_trans.mpr ⟨u,hu',hh y hy _ yu⟩)))
  · rintro ⟨f,hf,xf⟩
    obtain ⟨⟨t,ht,st⟩,l,hl,hn,u,hu,su⟩ := ex f hf
    refine ⟨mem_solid.mpr ⟨t,ht,region_mono st xf⟩,?_⟩
    have hxl := region_shift.mp (region_mono su xf)
    have hneg := c.sub 0 l c.zero hl
    have ha := h.away size hneg (sub_ne_zero.mpr hn.symm) (mem_solid.mpr ⟨u,hu,hxl⟩)
    intro hi
    apply ha
    let U := (fun z => z + pt l) ⁻¹' interior (solid T)
    have ho : IsOpen U := isOpen_interior.preimage (continuous_id.add continuous_const)
    have hus : U ⊆ translate (0-l) (solid T) := by
      intro z hz
      have hz' : z + pt l ∈ solid T := interior_subset hz
      change z - pt (0-l) ∈ solid T
      rw [pt_sub, pt_zero, zero_sub, sub_neg_eq_add]
      exact hz'
    exact interior_maximal hus ho (by simpa [U])

end Fedorov
