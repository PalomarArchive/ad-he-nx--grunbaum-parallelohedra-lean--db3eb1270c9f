module

public import Fedorov.Disk

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The max norm is convenient for coordinate estimates. Here we identify
the two ball models with the usual round Euclidean balls. -/
noncomputable section
namespace Fedorov
open Set Topology Metric

def round3 := {x : P | x.1^2 + x.2.1^2 + x.2.2^2 ≤ 1}
def round2 := {x : D2 | x.1^2 + x.2^2 ≤ 1}

private theorem mix_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s = 1) (x y : ℝ) :
    (r*x+s*y)^2 ≤ r*x^2+s*y^2 := by
  have eq : r*x^2+s*y^2-(r*x+s*y)^2 = r*s*(x-y)^2 := by
    rw [show r = 1-s by linarith]
    ring
  exact sub_nonneg.mp (eq.symm ▸ mul_nonneg (mul_nonneg hr hs) (sq_nonneg _))

private theorem bound {v : ℝ} (h : v^2 ≤ 1) : |v| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v+1),sq_nonneg (v-1)]

theorem euclidean3 : Nonempty (round3 ≃ₜ Metric.closedBall (0:P) 1) := by
  have cv : Convex ℝ round3 := by
    intro x hx y hy r s hr hs h
    simp only [round3,mem_setOf_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    linarith [mix_sq hr hs h x.1 y.1,mix_sq hr hs h x.2.1 y.2.1,mix_sq hr hs h x.2.2 y.2.2,
      mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs]
  have c : Continuous (fun x : P => x.1^2 + x.2.1^2 + x.2.2^2) := by fun_prop
  have cl : IsClosed round3 := isClosed_le c continuous_const
  have hi : (interior round3).Nonempty :=
    ⟨0,interior_maximal (s:=round3) (fun _ h => le_of_lt h)
      (isOpen_lt c (continuous_const (y:=(1:ℝ)))) (by change (0:ℝ)^2 + 0^2 + 0^2 < 1; norm_num)⟩
  have hb : Bornology.IsBounded round3 := by
    apply (Metric.isBounded_closedBall (x:=(0:P)) (r:=1)).subset
    intro x hx
    simp only [round3,mem_setOf_eq] at hx
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    refine ⟨bound ?_,bound ?_,bound ?_⟩ <;>
      linarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv hi hb
  rw [cl.closure_eq] at h
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

theorem euclidean2 : Nonempty (round2 ≃ₜ Disk) := by
  have cv : Convex ℝ round2 := by
    intro x hx y hy r s hr hs h
    simp only [round2,mem_setOf_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    linarith [mix_sq hr hs h x.1 y.1,mix_sq hr hs h x.2 y.2,
      mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs]
  have c : Continuous (fun x : D2 => x.1^2 + x.2^2) := by fun_prop
  have cl : IsClosed round2 := isClosed_le c continuous_const
  have hi : (interior round2).Nonempty :=
    ⟨0,interior_maximal (s:=round2) (fun _ h => le_of_lt h)
      (isOpen_lt c (continuous_const (y:=(1:ℝ)))) (by change (0:ℝ)^2 + 0^2 < 1; norm_num)⟩
  have hb : Bornology.IsBounded round2 := by
    apply (Metric.isBounded_closedBall (x:=(0:D2)) (r:=1)).subset
    intro x hx
    simp only [round2,mem_setOf_eq] at hx
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨bound (by linarith [sq_nonneg x.2]),bound (by linarith [sq_nonneg x.1])⟩
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv hi hb
  rw [cl.closure_eq] at h
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

theorem Ball3.round {K} (h : Ball3 K) : Nonempty (K ≃ₜ round3) := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := euclidean3
  exact ⟨e.trans f.symm⟩

theorem IsDisk.round {A} (h : IsDisk A) : Nonempty (A ≃ₜ round2) := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := euclidean2
  exact ⟨e.trans f.symm⟩

end Fedorov
