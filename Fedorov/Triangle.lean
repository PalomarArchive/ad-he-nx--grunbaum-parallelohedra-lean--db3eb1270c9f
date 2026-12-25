module

public import Fedorov.Planes

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov
open Set Topology

def cross {R : Type} [Mul R] [Sub R] (a b : R × R × R) :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

@[simp] theorem pt_cross (a b : V) : pt (cross a b) = cross (pt a) (pt b) := by
  simp [pt,cross]

theorem lin_cross_left (a b : P) : lin (cross a b) a = 0 := by
  simp [lin,cross]; ring
theorem lin_cross_right (a b : P) : lin (cross a b) b = 0 := by
  simp [lin,cross]; ring
theorem triple_cycle (a b c : P) : lin (cross a b) c = lin (cross b c) a := by
  simp [lin,cross]; ring

theorem dual_basis (u v n w : P) :
    lin (cross u v) n • w =
    lin (cross v n) w • u + lin (cross n u) w • v + lin (cross u v) w • n := by
  ext <;> simp [lin,cross] <;> ring

def tri (a b c : P) := convexHull ℝ ({a,b,c} : Set P)

theorem tri_in {a b c n : P} {d : ℝ} (ha : lin n a = d) (hb : lin n b = d) (hc : lin n c = d) :
    tri a b c ⊆ plane n d := by
  apply convexHull_min _ (plane_convex _ _)
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

theorem in_tri {a b c : P} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s ≤ 1) :
    a + r • (b-a) + s • (c-a) ∈ tri a b c := by
  have ha : a ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ tri a b c := subset_convexHull ℝ _ (by simp)
  have conv : Convex ℝ (tri a b c) := convex_convexHull _ _
  rcases hs.eq_or_lt with h₀|h₀
  · have hh := conv ha hb (show 0 ≤ 1-r by linarith) hr (by ring)
    rw [← h₀,zero_smul,add_zero]
    convert hh using 1
    ext <;> simp <;> ring
  rcases h.eq_or_lt with h₁|h₁
  · have hh := conv hb hc hr hs h₁
    have e : s = 1-r := by linarith
    convert hh using 1
    rw [e]; ext <;> simp <;> ring
  have ht : 0 < 1-s := by linarith
  have hh := conv ha hb (div_nonneg (show 0 ≤ 1-r-s by linarith) ht.le)
    (div_nonneg hr ht.le) (by field_simp; ring)
  have h' := conv hh hc ht.le hs (by ring)
  convert h' using 1
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']
  ext <;> simp <;> ring

theorem tri_flat {a b c : P} (hn : cross (b-a) (c-a) ≠ 0) :
    Flat (plane (cross (b-a) (c-a)) (lin (cross (b-a) (c-a)) a)) (tri a b c) := by
  let u := b-a
  let v := c-a
  let n := cross u v
  let N := lin n n
  let r := fun x => lin (cross v n) (x-a)
  let s := fun x => lin (cross n u) (x-a)
  have np : 0 < N := lin_pos hn
  have un : lin n (b-a) = 0 := lin_cross_left _ _
  have vn : lin n (c-a) = 0 := lin_cross_right _ _
  rw [lin_sub,sub_eq_zero] at un vn
  apply flat_of_convex hn (tri_in rfl un vn) (convex_convexHull _ _)
  let U := {x : P | 0 < r x ∧ 0 < s x ∧ r x+s x < N}
  have cr : Continuous r := by unfold r; fun_prop
  have cs : Continuous s := by unfold s; fun_prop
  have ho : IsOpen U := (isOpen_lt continuous_const cr).inter
    ((isOpen_lt continuous_const cs).inter (isOpen_lt (cr.add cs) continuous_const))
  let p := a + (1/3:ℝ) • u + (1/3:ℝ) • v
  have rp : r p = N/3 := by
    unfold r p
    have eq : lin (cross v n) u = N := (triple_cycle u v n).symm
    rw [lin_sub,lin_add,lin_add,lin_smul,lin_smul,lin_cross_left,eq]; ring
  have sp : s p = N/3 := by
    unfold s p
    have eq : lin (cross n u) v = N := triple_cycle n u v
    rw [lin_sub,lin_add,lin_add,lin_smul,lin_smul,lin_cross_right,eq]; ring
  have hp : lin n p = lin n a := by
    unfold p u v
    rw [lin_add,lin_add,lin_smul,lin_smul,lin_sub,lin_sub,un,vn]; ring
  refine ⟨p,hp,U,ho,⟨by linarith,by linarith,by linarith⟩,?_⟩
  rintro x ⟨⟨xr,xs,xt⟩,xh⟩
  have xh' : lin n (x-a) = 0 := by rw [lin_sub,show lin n x = lin n a from xh,sub_self]
  have dec : N • (x-a) = r x • u + s x • v := by
    have he := dual_basis u v n (x-a)
    change N • (x-a) = r x • u + s x • v + lin n (x-a) • n at he
    rwa [xh',zero_smul,add_zero] at he
  have eq : x = a + (r x / N) • (b-a) + (s x / N) • (c-a) := by
    apply (smul_right_injective P np.ne')
    dsimp only
    rw [smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ np.ne',mul_div_cancel₀ _ np.ne']
    rw [smul_sub] at dec
    rw [add_assoc (N • a)]
    exact (by rw [← dec,add_sub_cancel] : N • x = N • a + (r x • u + s x • v))
  exact eq.symm ▸ in_tri (div_nonneg xr.le np.le) (div_nonneg xs.le np.le)
    (by rw [← add_div]; exact (div_le_iff₀ np).mpr (by simpa using xt.le))

theorem flat_hull3 {a b c : V} {n : V} {d : ℤ} (hn : n ≠ 0)
    (ha : dot n a = d) (hb : dot n b = d) (hc : dot n c = d)
    (crossne : cross (b-a) (c-a) ≠ (0:V)) :
    Flat (plane (pt n) d) (tri (pt a) (pt b) (pt c)) := by
  have hh : cross (pt b-pt a) (pt c-pt a) ≠ 0 := by
    rw [← pt_sub,← pt_sub,← pt_cross,← pt_zero]
    exact pt_inj.ne crossne
  have h := tri_flat hh
  have h' : IsPlane (plane (pt n) d) :=
    ⟨_,_,fun h => hn (pt_inj (h.trans pt_zero.symm)),rfl⟩
  rw [← h.unique h' (tri_in (by simp [ha]) (by simp [hb]) (by simp [hc]))]
  exact h

end Fedorov
