module

public import Fedorov.Theorem1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A small bounded displacement field, interpolated on the entire grid,
gives an ambient homeomorphism. The proof uses the product sup norm. -/
noncomputable section
namespace Fedorov
open Set Topology NNReal

theorem lipschitz_hat (v : V) : LipschitzWith 2 (fun x => hat x v) := by
  have g : LipschitzWith 1 (fun x : P => x - pt v) := by
    simpa using (LipschitzWith.id (α:=P)).sub (LipschitzWith.const (pt v))
  have a : LipschitzWith 1 (fun x : P => (x - pt v).1) := by
    simpa [Function.comp_def] using LipschitzWith.prod_fst.comp g
  have e : LipschitzWith 1 (fun x : P => (x - pt v).2) := by
    simpa [Function.comp_def] using LipschitzWith.prod_snd.comp g
  have b : LipschitzWith 1 (fun x : P => (x - pt v).2.1) := by
    simpa [Function.comp_def] using LipschitzWith.prod_fst.comp e
  have c : LipschitzWith 1 (fun x : P => (x - pt v).2.2) := by
    simpa [Function.comp_def] using LipschitzWith.prod_snd.comp e
  have z := LipschitzWith.const (α:=P) (0:ℝ)
  have one := LipschitzWith.const (α:=P) (1:ℝ)
  have low := z.min (a.min (b.min c))
  have high := z.max (a.max (b.max c))
  simpa [hat,oscill,one_add_one_eq_two] using z.max (one.sub (high.sub low))

def interpol (D : V → P) (x : P) :=
  ∑ v ∈ (exists_region x).choose.bag, hat x v • D v

theorem interpol_eq (D : V → P) {s : Bag} {x} (hx : x ∈ region s) :
    interpol D x = ∑ v ∈ s, hat x v • D v := by
  apply sum_agree
  · intro v hv
    rw [(exists_region x).choose_spec v hv,zero_smul]
  · intro v hv
    rw [hx v hv,zero_smul]

theorem interpol_vertex (D : V → P) (v : V) : interpol D (pt v) = D v := by
  have hv : pt v ∈ region {v} := vertex_mem (by simp)
  have e := (reconstruct hv).1.one
  simp at e
  rw [interpol_eq D hv,Finset.sum_singleton,e,one_smul]

def Small (D : V → P) := ∀ v, ‖D v‖ ≤ 1/32

theorem interpol_small {D} (h : Small D) (x) : ‖interpol D x‖ ≤ 1/32 := by
  obtain ⟨t,ht⟩ := exists_region x
  rw [interpol_eq D ht]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v ∈ t.bag, hat x v * (1/32) := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_smul,Real.norm_of_nonneg (hat_nn x v)]
      exact mul_le_mul_of_nonneg_left (h _) (hat_nn x v)
    _ = _ := by rw [← Finset.sum_mul,(reconstruct ht).1.one,one_mul]

theorem interpol_lip {D} (h : Small D) : LipschitzWith (1/2) (interpol D) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  obtain ⟨t,ht⟩ := exists_region x
  obtain ⟨u,hu⟩ := exists_region y
  let s := t.bag ∪ u.bag
  have hx : x ∈ region s := region_mono Finset.subset_union_left ht
  have hy : y ∈ region s := region_mono Finset.subset_union_right hu
  rw [interpol_eq D hx,interpol_eq D hy,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v ∈ s, (2 * ‖x-y‖)*(1/32) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← sub_smul,norm_smul]
      have hp := lipschitzWith_iff_norm_sub_le.mp (lipschitz_hat v) x y
      norm_num at hp
      exact mul_le_mul hp (h v) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      have lim : s.card ≤ 8 := (Finset.card_union_le _ _).trans (by simp)
      rw [Finset.sum_const,nsmul_eq_mul]
      have lim' : (s.card:ℝ) ≤ 8 := by exact_mod_cast lim
      norm_num
      nlinarith [mul_le_mul_of_nonneg_right lim' (norm_nonneg (x-y))]

def move (D : V → P) (x : P) := x + interpol D x

theorem move_lower {D} (h : Small D) (x y : P) : ‖x-y‖ ≤ 2 * ‖move D x - move D y‖ := by
  have upper := lipschitzWith_iff_norm_sub_le.mp (interpol_lip h) x y
  norm_num at upper
  have b := norm_sub_le (move D x - move D y) (interpol D x - interpol D y)
  rw [show (move D x - move D y) - (interpol D x - interpol D y) = x-y by unfold move; abel] at b
  linarith

theorem move_bij {D} (h : Small D) : Function.Bijective (move D) := by
  constructor
  · intro x y eq
    have := move_lower h x y
    rw [eq,sub_self,norm_zero,mul_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
  intro y
  let g := fun x => y - interpol D x
  have hg : ContractingWith (1/2) g := by
    refine ⟨by norm_num,?_⟩
    simpa [g] using (LipschitzWith.const y).sub (interpol_lip h)
  let x := ContractingWith.fixedPoint g hg
  have he : y - interpol D x = x := hg.fixedPoint_isFixedPt
  exact ⟨x,(sub_eq_iff_eq_add.mp he).symm⟩

def warp {D} (h : Small D) : P ≃ₜ P where
  toEquiv := Equiv.ofBijective _ (move_bij h)
  continuous_toFun := continuous_id.add (interpol_lip h).continuous
  continuous_invFun := by
    let e := Equiv.ofBijective _ (move_bij h)
    have lip : LipschitzWith 2 e.symm := by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro x y
      have h' := move_lower h (e.symm x) (e.symm y)
      change ‖e.symm x - e.symm y‖ ≤ 2 * ‖e (e.symm x) - e (e.symm y)‖ at h'
      simpa using h'
    exact lip.continuous

theorem warp_pt {D} (h : Small D) (v) : warp h (pt v) = pt v + D v := by
  change pt v + interpol D (pt v) = _
  rw [interpol_vertex]

theorem warp_on {D} (h : Small D) {s x} (hx : x ∈ region s) :
    warp h x = ∑ v ∈ s, hat x v • (warp h (pt v)) := by
  change x + interpol D x = _
  simp only [warp_pt,smul_add,Finset.sum_add_distrib,interpol_eq D hx]
  exact congrArg (· + ∑ v ∈ s, hat x v • D v) (reconstruct hx).2.symm

theorem warp_convex {D} (h : Small D) {s} (hr : Regular s) : Convex ℝ (warp h '' region s) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  refine ⟨_,region_convex hr hx hy ha hb he,?_⟩
  rw [warp_on h (region_convex hr hx hy ha hb he),warp_on h hx,warp_on h hy]
  simp only [hat_combo hr hx hy ha hb he,add_smul,mul_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum]

theorem warp_hull {D} (h : Small D) {s} (hr : Regular s) :
    warp h '' region s = convexHull ℝ ((fun v => warp h (pt v)) '' ↑s) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [warp_on h hx]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hat_nn x v) (reconstruct hx).1.one
      (fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩)
  · apply convexHull_min _ (warp_convex h hr)
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨pt v,vertex_mem hv,rfl⟩

theorem warp_triangle {D} (h : Small D) {a b c} (hr : Regular {a,b,c}) :
    warp h '' region {a,b,c} = tri (warp h (pt a)) (warp h (pt b)) (warp h (pt c)) := by
  simp [warp_hull h hr,tri,Set.image_insert_eq]

theorem warp_shift {D} (h : Small D) {l : V} (per : ∀ v, D (l+v) = D v) (x) :
    warp h (pt l + x) = pt l + warp h x := by
  obtain ⟨t,ht⟩ := exists_region x
  have ht' : pt l+x ∈ region (shift l t.bag) := region_shift.mpr (by simpa)
  change pt l + x + interpol D (pt l + x) = pt l + (x + interpol D x)
  rw [interpol_eq D ht',interpol_eq D ht,shift,Finset.sum_image,add_assoc]
  · simp only [per,hat_shift]
  · intro a _ b _ he; exact add_left_cancel he

theorem warp_tiles {D} (h : Small D) {L K} (per : ∀ l, L l → ∀ v, D (l+v) = D v)
    (tiles : Tiles L K) : Tiles L (warp h '' K) := by
  have eq (l : V) (hl : L l) : translate l (warp h '' K) = warp h '' translate l K := by
    ext x
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨pt l+z,show pt l+z-pt l ∈ K by simpa,by rw [warp_shift h (per l hl),he,add_sub_cancel]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z-pt l,hz,by
        have := warp_shift h (per l hl) (z-pt l)
        rw [add_sub_cancel] at this
        exact (sub_eq_iff_eq_add'.mpr this).symm⟩
  constructor
  · intro x
    obtain ⟨l,hl,hx⟩ := tiles.1 ((warp h).symm x)
    exact ⟨l,hl,by rw [eq l hl]; exact ⟨_,hx,(warp h).apply_symm_apply x⟩⟩
  · intro l m hl hm hn
    rw [eq l hl,eq m hm,← Homeomorph.image_interior,← Homeomorph.image_interior,
      disjoint_image_iff (warp h).injective]
    exact tiles.2 l m hl hm hn

end Fedorov
