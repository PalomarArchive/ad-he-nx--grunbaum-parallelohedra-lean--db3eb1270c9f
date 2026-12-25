module

public import Fedorov.Deform

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A uniform determinant estimate for every tetrahedron in the infinite
grid. Columns are successive steps, expressed in the step order of the
undeformed tetrahedron. The undeformed determinant is one in this frame. -/
noncomputable section
namespace Fedorov

private theorem det_positive {a b c : P} (ha : ‖a-(1,0,0)‖ ≤ 1/16)
    (hb : ‖b-(0,1,0)‖ ≤ 1/16) (hc : ‖c-(0,0,1)‖ ≤ 1/16) :
    0 < lin a (cross b c) := by
  simp only [Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff] at ha hb hc
  obtain ⟨aa,ab,ac⟩ := ha
  obtain ⟨ba,bb,bc⟩ := hb
  obtain ⟨ca,cb,cc⟩ := hc
  have diag {x : ℝ} (h : |x-1| ≤ 1/16) : 15/16 ≤ x ∧ |x| ≤ 17/16 := by
    rw [abs_le] at h
    exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have bound {x y z : ℝ} (hx : |x| ≤ 1/16) (hy : |y| ≤ 1/16) (hz : |z| ≤ 17/16) :
      -(17/4096) ≤ x*y*z ∧ x*y*z ≤ 17/4096 := by
    rw [← abs_le,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (by norm_num)) hz
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have lower : (15/16:ℝ)*(15/16)*(15/16) ≤ a.1*b.2.1*c.2.2 :=
    mul_le_mul (mul_le_mul (diag aa).1 (diag bb).1 (by norm_num)
      ((show (0:ℝ) ≤ 15/16 by norm_num).trans (diag aa).1)) (diag cc).1 (by norm_num)
      (mul_nonneg ((show (0:ℝ) ≤ 15/16 by norm_num).trans (diag aa).1)
        ((show (0:ℝ) ≤ 15/16 by norm_num).trans (diag bb).1))
  have p := bound bc cb (diag aa).2
  have q := bound ab ba (diag cc).2
  have r := bound ac ca (diag bb).2
  have s := bound ab bc (ca.trans (by norm_num : (1:ℝ)/16 ≤ 17/16))
  have t := bound ac ba (cb.trans (by norm_num : (1:ℝ)/16 ≤ 17/16))
  unfold lin cross
  linarith only [lower,p.2,q.2,r.2,s.1,t.1]

def column (t : Cell) (E : P → P) (u v : V) :=
  t.ord.rev.run (E (pt (t.vert v)) - E (pt (t.vert u)))

def signedVolume6 (t : Cell) (E : P → P) :=
  lin (column t E v0 v1) (cross (column t E v1 v2) (column t E v2 v3))

private theorem reorder (o : Order) (x y : P) :
    ‖o.run x - o.run y‖ = ‖x - y‖ := by
  cases o <;> simp [Prod.norm_def,Order.run,max_comm,max_left_comm]

theorem column_bound (t : Cell) {D} (h : Small D) (u v : V) :
    ‖column t (warp h) u v - column t id u v‖ ≤ 1/16 := by
  rw [column,column,reorder,warp_pt,warp_pt,id_eq,id_eq]
  rw [show (pt (t.vert v) + D (t.vert v) - (pt (t.vert u) + D (t.vert u))) -
    (pt (t.vert v) - pt (t.vert u)) = D (t.vert v) - D (t.vert u) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num))

theorem column_id (t : Cell) (u v : V) : column t id u v = pt (v-u) := by
  rw [column,id_eq,id_eq,← pt_sub,Cell.vert,Cell.vert,add_sub_add_left_eq_sub]
  cases t.ord <;> rfl

theorem standard_orientation (t : Cell) : signedVolume6 t id = 1 := by
  simp [signedVolume6,column_id,pt,lin,cross,v0,v1,v2,v3]

theorem orientation (t : Cell) {D} (h : Small D) : 0 < signedVolume6 t (warp h) := by
  have a := column_bound t h v0 v1
  have b := column_bound t h v1 v2
  have c := column_bound t h v2 v3
  rw [column_id,show pt (v1-v0) = (1,0,0) by norm_num [pt,v0,v1]] at a
  rw [column_id,show pt (v2-v1) = (0,1,0) by norm_num [pt,v1,v2]] at b
  rw [column_id,show pt (v3-v2) = (0,0,1) by norm_num [pt,v2,v3]] at c
  exact det_positive a b c

end Fedorov
