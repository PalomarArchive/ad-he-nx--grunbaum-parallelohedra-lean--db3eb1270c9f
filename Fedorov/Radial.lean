module

public import Fedorov.Facets

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The (8,8,1) semicross. We work in fine-grid coordinates, so a unit
cube of the paper has side four. The three rectangular arms share a
common interior point. A radial map gives an ambient homeomorphism. -/
noncomputable section
namespace Fedorov.Semi
open Set Topology Metric

def center : P := (2,2,2)
def gauge (x : P) :=
  max (max (max (-x.1/2) (x.1/34)) (max (-x.2.1/2) (x.2.1/34)))
    (max (max (-x.2.2/2) (x.2.2/6))
      (max (min (x.1/2) (x.2.1/2)) (max (min (x.1/2) (x.2.2/2)) (min (x.2.1/2) (x.2.2/2)))))

def K := {x : P | gauge (x-center) ≤ 1}

theorem gauge_cont : Continuous gauge := by
  unfold gauge; fun_prop

theorem gauge_scale (x : P) {a : ℝ} (ha : 0 ≤ a) : gauge (a • x) = a * gauge x := by
  simp only [gauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_max_of_nonneg _ _ ha,
    mul_min_of_nonneg _ _ ha,← mul_div_assoc,mul_neg]

theorem gauge_bounds (x : P) : ‖x‖ ≤ 34*gauge x ∧ gauge x ≤ ‖x‖ := by
  have a : -x.1/2 ≤ gauge x ∧ x.1/34 ≤ gauge x ∧ -x.2.1/2 ≤ gauge x ∧ x.2.1/34 ≤ gauge x ∧
      -x.2.2/2 ≤ gauge x ∧ x.2.2/6 ≤ gauge x := by
    have e := le_refl (gauge x)
    generalize h : gauge x = t at *
    conv_lhs at e => rw [← h]
    simp only [gauge,max_le_iff] at e
    tauto
  have l : |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ := by
    simp [Prod.norm_def,Real.norm_eq_abs]
  constructor
  · simp only [Prod.norm_def, Real.norm_eq_abs,max_le_iff,abs_le]
    rcases a with ⟨a,b,c,d,e,f⟩
    constructor
    · constructor <;> linarith
    constructor <;> constructor <;> linarith
  · generalize h : ‖x‖ = t at *
    simp only [abs_le] at l
    rcases l with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
    simp only [gauge,max_le_iff,min_le_iff]
    repeat' first | constructor | left | linarith

theorem gauge_pos {x : P} (h : x ≠ 0) : 0 < gauge x := by
  linarith [(gauge_bounds x).1,norm_pos_iff.mpr h]

theorem ratio_cont (a b : P → ℝ) (ca : Continuous a) (cb : Continuous b)
    (pa : ∀ x, x ≠ 0 → 0 < a x) (pb : ∀ x, x ≠ 0 → 0 < b x)
    (bound : ∀ x, a x ≤ 34 * b x) : Continuous (fun x => (a x / b x) • x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/34, by positivity, ?_⟩
    intro x h
    rw [dist_zero_right] at h
    rw [smul_zero,dist_zero_right,norm_smul]
    by_cases hz : x = 0
    · simpa [hz]
    rw [Real.norm_of_nonneg (div_pos (pa x hz) (pb x hz)).le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (pb x hz)).mpr (bound x)) (norm_nonneg _)) (by linarith)
  exact (ca.continuousAt.div cb.continuousAt (pb x hx).ne').smul continuousAt_id

def stretch : P ≃ₜ P where
  toFun x := (gauge x / ‖x‖) • x
  invFun x := (‖x‖ / gauge x) • x
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have hg := gauge_pos hx
    have hp := div_pos hg hn
    simp only [norm_smul,Real.norm_of_nonneg hp.le,gauge_scale x hp.le,smul_smul]
    rw [show (gauge x / ‖x‖ * ‖x‖) / (gauge x / ‖x‖ * gauge x) * (gauge x / ‖x‖) = 1 by
      field_simp,one_smul]
  right_inv x := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_pos_iff.mpr hx
    have hg := gauge_pos hx
    have hp := div_pos hn hg
    simp only [norm_smul,Real.norm_of_nonneg hp.le,gauge_scale x hp.le,smul_smul]
    rw [show (‖x‖ / gauge x * gauge x) / (‖x‖ / gauge x * ‖x‖) * (‖x‖ / gauge x) = 1 by
      field_simp,one_smul]
  continuous_toFun := ratio_cont _ _ gauge_cont continuous_norm (fun _ => gauge_pos)
    (fun _ => norm_pos_iff.mpr) (fun x => by linarith [(gauge_bounds x).2,norm_nonneg x])
  continuous_invFun := ratio_cont _ _ continuous_norm gauge_cont (fun _ => norm_pos_iff.mpr)
    (fun _ => gauge_pos) (fun x => (gauge_bounds x).1)

def radial := (Homeomorph.subRight center).trans stretch

theorem radial_norm (x) : ‖radial x‖ = gauge (x-center) := by
  change ‖(gauge (x-center) / ‖x-center‖) • (x-center)‖ = _
  by_cases h : x-center = 0
  · simp [h,gauge]
  rw [norm_smul,Real.norm_of_nonneg (div_pos (gauge_pos h) (norm_pos_iff.mpr h)).le,
    div_mul_cancel₀ _ (norm_pos_iff.mpr h).ne']

theorem radial_image : radial '' K = closedBall (0:P) 1 := by
  rw [← radial.image_preimage (closedBall (0:P) 1)]
  congr 1
  ext x
  simp [K,radial_norm]

theorem ball3 : Ball3 K := ⟨(radial.image _).trans (Homeomorph.setCongr radial_image)⟩

theorem compact : IsCompact K := by
  have h := (isCompact_closedBall (0:P) 1).image radial.symm.continuous
  rwa [← radial_image,radial.image_symm,Set.preimage_image_eq _ radial.injective] at h

theorem regular : closure (interior K) = K := by
  apply Set.image_injective.mpr radial.injective
  rw [Homeomorph.image_closure,Homeomorph.image_interior,radial_image,
    interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0),closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]

theorem inK {p : P} : p ∈ K ↔
    0 ≤ p.1 ∧ p.1 ≤ 36 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 36 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 8 ∧
    (p.1 ≤ 4 ∨ p.2.1 ≤ 4) ∧ (p.1 ≤ 4 ∨ p.2.2 ≤ 4) ∧ (p.2.1 ≤ 4 ∨ p.2.2 ≤ 4) := by
  simp only [K,mem_setOf_eq,gauge,center,Prod.fst_sub,Prod.snd_sub,max_le_iff,min_le_iff]
  simp only [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 34),div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
  simp only [and_assoc]
  repeat' first | apply and_congr | apply or_congr | (constructor <;> intro h <;> linarith)

theorem intK {p : P} : p ∈ interior K ↔
    0 < p.1 ∧ p.1 < 36 ∧ 0 < p.2.1 ∧ p.2.1 < 36 ∧ 0 < p.2.2 ∧ p.2.2 < 8 ∧
    (p.1 < 4 ∨ p.2.1 < 4) ∧ (p.1 < 4 ∨ p.2.2 < 4) ∧ (p.2.1 < 4 ∨ p.2.2 < 4) := by
  rw [← Set.preimage_image_eq (interior K) radial.injective,Set.mem_preimage, Homeomorph.image_interior,
    radial_image,interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0),Metric.mem_ball,dist_zero_right,radial_norm]
  simp only [gauge,center,Prod.fst_sub,Prod.snd_sub,max_lt_iff,min_lt_iff]
  simp only [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ (by norm_num : (0:ℝ) < 34),div_lt_iff₀ (by norm_num : (0:ℝ) < 6)]
  simp only [and_assoc]
  repeat' first | apply and_congr | apply or_congr | (constructor <;> intro h <;> linarith)

theorem inner : (interior K).Nonempty := ⟨center,intK.mpr (by norm_num [center])⟩

end Fedorov.Semi
