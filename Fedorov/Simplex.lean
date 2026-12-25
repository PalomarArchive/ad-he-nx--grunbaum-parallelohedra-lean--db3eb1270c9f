module

public import Fedorov.Grid

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The support test is exact, including on lower-dimensional intersections. -/
noncomputable section
namespace Fedorov
open Set Topology

def region (s : Bag) : Set P := {x | ∀ v, v ∉ s → hat x v = 0}

theorem mem_of_pos {s : Bag} {x : P} (hx : x ∈ region s) {v : V} (hv : 0 < hat x v) :
    v ∈ s := by
  by_contra hn
  exact hv.ne' (hx v hn)

theorem region_mono {s t : Bag} (h : s ⊆ t) : region s ⊆ region t :=
  fun _ hx v hv => hx v (mt (@h v) hv)

theorem region_inter {s t : Bag} {x : P} (hs : x ∈ region s) (ht : x ∈ region t) :
    x ∈ region (s ∩ t) := by
  intro v hv
  by_cases h : v ∈ s
  · exact ht v (fun k => hv (Finset.mem_inter.mpr ⟨h,k⟩))
  exact hs v h

theorem closed_region (s : Bag) : IsClosed (region s) := by
  simp only [region, Set.setOf_forall]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_eq (continuous_hat v) continuous_const))

def bary (s : Bag) (w : V → ℝ) : P := ∑ v ∈ s, w v • pt v

structure Weights (s : Bag) (w : V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ w v
  off : ∀ v, v ∉ s → w v = 0
  one : ∑ v ∈ s, w v = 1

def Regular (s : Bag) : Prop := ∀ w, Weights s w → hat (bary s w) = w

theorem sum_agree {M : Type*} [AddCommMonoid M] {s t : Bag} {f : V → M}
    (hs : ∀ v, v ∉ s → f v = 0) (ht : ∀ v, v ∉ t → f v = 0) :
    ∑ v ∈ s, f v = ∑ v ∈ t, f v := by
  calc
    _ = ∑ v ∈ s ∪ t, f v := Finset.sum_subset Finset.subset_union_left (fun v _ => hs v)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun v _ => ht v)).symm

theorem Regular.sub {s t : Bag} (h : Regular t) (hst : s ⊆ t) : Regular s := by
  intro w hw
  have off : ∀ v, v ∉ t → w v = 0 := fun v hv => hw.off v (mt (@hst v) hv)
  have he : bary s w = bary t w := Finset.sum_subset hst
    (fun v _ hv => by rw [hw.off v hv, zero_smul])
  rw [he]
  exact h w ⟨hw.nn, off, (sum_agree off hw.off).trans hw.one⟩

theorem Cell.sum {M : Type*} [AddCommMonoid M] (t : Cell) (f : V → M) :
    (∑ v ∈ t.bag, f v) = f (t.vert v0) + (f (t.vert v1) + (f (t.vert v2) + f (t.vert v3))) := by
  simp [Cell.bag, t.inj.eq_iff, v0,v1,v2,v3]

@[simp] theorem Cell.card (t : Cell) : t.bag.card = 4 := by
  simp [Cell.bag, t.inj.eq_iff, v0,v1,v2,v3]

theorem Cell.mix (t : Cell) (a b c d : ℝ) (h : a+(b+(c+d)) = 1) :
    a • pt (t.vert v0) + (b • pt (t.vert v1) + (c • pt (t.vert v2) + d • pt (t.vert v3))) =
    t.loc (b+(c+d),c+d,d) := by
  rw [show a = 1 - (b+(c+d)) by linarith]
  rcases t with ⟨v,o⟩
  cases o <;> ext <;> simp [loc, vert, Order.run, pt,v0,v1,v2,v3] <;> ring

theorem Cell.reg (t : Cell) : Regular t.bag := by
  intro w hw
  have h := hw.one
  rw [t.sum] at h
  have ha := hw.nn (t.vert v0)
  have hb := hw.nn (t.vert v1)
  have hc := hw.nn (t.vert v2)
  have hd := hw.nn (t.vert v3)
  unfold bary
  rw [t.sum, t.mix _ _ _ _ h]
  funext v
  rw [t.hats (by linarith) (by linarith) (by linarith) hd]
  split_ifs with a b c d
  · subst v; linarith
  · subst v; ring
  · subst v; ring
  · subst v; rfl
  · exact (hw.off v (by simp [bag,a,b,c,d])).symm

theorem Cell.rep (t : Cell) {a b c : ℝ} (h₁ : a ≤ 1) (h₂ : b ≤ a) (h₃ : c ≤ b) (h₄ : 0 ≤ c) :
    let x := t.loc (a,b,c)
    Weights t.bag (hat x) ∧ bary t.bag (hat x) = x := by
  have hs : (1-a) + (a-b + (b-c+c)) = 1 := by ring
  constructor
  · refine ⟨hat_nn _, ?_, ?_⟩
    · intro v hv
      simp only [bag, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [t.hats h₁ h₂ h₃ h₄]
      simp [hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
    · rw [t.sum]
      simp only [t.hats h₁ h₂ h₃ h₄, t.inj.eq_iff]
      norm_num [v0,v1,v2,v3]
  · unfold bary
    rw [t.sum]
    simp only [t.hats h₁ h₂ h₃ h₄, t.inj.eq_iff]
    convert t.mix _ _ _ _ hs using 1; norm_num [v0,v1,v2,v3]
    rw [sub_add_cancel, sub_add_cancel]

theorem exists_region (x : P) : ∃ t : Cell, x ∈ region t.bag := by
  obtain ⟨t,a,b,c,rfl,ha,hb,hc,hd⟩ := grid_cover x
  exact ⟨t, (t.rep ha hb hc hd).1.off⟩

theorem reconstruct {s : Bag} {x : P} (hx : x ∈ region s) :
    Weights s (hat x) ∧ bary s (hat x) = x := by
  obtain ⟨t,a,b,c,rfl,ha,hb,hc,hd⟩ := grid_cover x
  obtain ⟨h,e⟩ := t.rep ha hb hc hd
  refine ⟨⟨hat_nn _,hx,(sum_agree hx h.off).trans h.one⟩, ?_⟩
  refine Eq.trans ?_ e
  apply sum_agree
  · intro v hv; rw [hx v hv, zero_smul]
  · intro v hv; rw [h.off v hv, zero_smul]

theorem exists_pos (x : P) : ∃ v, 0 < hat x v := by
  obtain ⟨_,hx⟩ := exists_region x
  by_contra! h
  have hz : ∀ v, hat x v = 0 := fun v => le_antisymm (h v) (hat_nn x v)
  have := (reconstruct hx).1.one
  simp [hz] at this

theorem singleton_region (v : V) : region {v} = {pt v} := by
  ext x
  constructor
  · intro h
    obtain ⟨hw, he⟩ := reconstruct h
    have := hw.one
    simp at this
    simpa [bary, this, eq_comm] using he
  · rintro (rfl : x = pt v)
    have h := (Cell.mk v .xyz).hats (x:=0) (y:=0) (z:=0)
      (by norm_num) le_rfl le_rfl le_rfl
    intro w hw
    have : w ≠ v := by simpa using hw
    simpa [Cell.loc, Cell.vert, Order.run, v0, this, show (0,0,0) = (0:V) from rfl,
      show (0,0,0) = (0:P) from rfl] using h w

theorem region_convex {s : Bag} (hs : Regular s) : Convex ℝ (region s) := by
  intro x hx y hy a b ha hb hab
  let w := fun v => a * hat x v + b * hat y v
  obtain ⟨u,ux⟩ := reconstruct hx
  obtain ⟨v,vy⟩ := reconstruct hy
  have hw : Weights s w := by
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hat_nn x i)) (mul_nonneg hb (hat_nn y i)), ?_, ?_⟩
    · intro i hi; simp [w,hx i hi,hy i hi]
    · simp [w,Finset.sum_add_distrib,← Finset.mul_sum,u.one,v.one,hab]
  have e : bary s w = a • x + b • y := by
    simp only [bary,w,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
    change a • bary s (hat x) + b • bary s (hat y) = _
    rw [ux,vy]
  rw [← e]
  intro i hi
  rw [hs w hw, hw.off i hi]

end Fedorov
