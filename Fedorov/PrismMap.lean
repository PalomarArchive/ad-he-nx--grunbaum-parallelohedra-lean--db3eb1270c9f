module

public import Fedorov.Theorem1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The L-shaped tricube from Section 1.1. A piecewise linear homeomorphism
carries the model hexagonal prism to the tricube. The six sectors are
bounded by the two coordinate axes and the diagonal in centered coordinates. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

def f (x y : ℝ) :=
  if y ≤ x then 3*(x-y) + min x 0 + max y 0 else max y 0 + min x 0

def g (x y : ℝ) :=
  if y ≤ x then (x+3*y)/6 + min (x+3*y) 0/12 - min (x-3*y) 0/6
  else (3*x-y)/6 + min (y+3*x) 0/6 + max (3*x-y) 0/3

theorem cf {α : Type} [TopologicalSpace α] {x y : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun t => f (x t) (y t)) := by
  unfold f
  apply continuous_if_le hy hx (by fun_prop) (by fun_prop)
  intro t he
  rw [he]; ring

theorem cg {α : Type} [TopologicalSpace α] {x y : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun t => g (x t) (y t)) := by
  unfold g
  apply continuous_if_le hy hx (by fun_prop) (by fun_prop)
  intro t he
  rw [he]
  simp only [min_def,max_def]
  split_ifs <;> linarith

def fan (x y a b : ℝ) :=
  (x ≤ 0 ∧ a = 4*x-3*y ∧ b = y) ∨
  (0 ≤ x ∧ y ≤ 0 ∧ a = 3*(x-y) ∧ b = x+y) ∨
  (0 ≤ y ∧ a = 3*x-2*y ∧ b = x)

theorem f_spec {x y : ℝ} (h : y ≤ x) : f y x ≤ f x y ∧ fan x y (f x y) (f y x) := by
  have fst : f x y = 3*(x-y) + min x 0 + max y 0 := if_pos h
  have snd : f y x = max x 0 + min y 0 := by
    rcases h.eq_or_lt with rfl|lt
    · simp [f,add_comm]
    exact if_neg lt.not_ge
  rw [fst,snd]
  by_cases hx : x ≤ 0
  · rw [min_eq_left hx,max_eq_right hx,min_eq_left (h.trans hx),max_eq_right (h.trans hx)]
    exact ⟨by linarith,Or.inl ⟨hx,by ring,by ring⟩⟩
  have hx' := le_of_not_ge hx
  rw [min_eq_right hx',max_eq_left hx']
  by_cases hy : y ≤ 0
  · rw [min_eq_left hy,max_eq_right hy]
    exact ⟨by linarith,Or.inr (Or.inl ⟨hx',hy,by ring,rfl⟩)⟩
  have hy' := le_of_not_ge hy
  rw [min_eq_right hy',max_eq_left hy']
  exact ⟨by linarith,Or.inr (Or.inr ⟨hy',by ring,by ring⟩)⟩

theorem g_spec {a b : ℝ} (h : b ≤ a) : g b a ≤ g a b ∧ fan (g a b) (g b a) a b := by
  have fst : g a b = (a+3*b)/6 + min (a+3*b) 0/12 - min (a-3*b) 0/6 := if_pos h
  have snd : g b a = (3*b-a)/6 + min (a+3*b) 0/6 + max (3*b-a) 0/3 := by
    rcases h.eq_or_lt with rfl|lt
    · simp only [g,le_refl,if_true,min_def,max_def]
      split_ifs <;> linarith
    exact if_neg lt.not_ge
  rw [fst,snd]
  by_cases hh : a+3*b ≤ 0
  · rw [min_eq_left hh,min_eq_right (by linarith : 0 ≤ a-3*b),max_eq_right (by linarith : 3*b-a ≤ 0)]
    exact ⟨by linarith,Or.inl ⟨by linarith,by linarith,by linarith⟩⟩
  rw [min_eq_right (le_of_not_ge hh)]
  by_cases hl : a-3*b ≤ 0
  · rw [min_eq_left hl,max_eq_left (by linarith : 0 ≤ 3*b-a)]
    exact ⟨by linarith,Or.inr (Or.inr ⟨by linarith,by linarith,by linarith⟩)⟩
  rw [min_eq_right (le_of_not_ge hl),max_eq_right (by linarith : 3*b-a ≤ 0)]
  exact ⟨by linarith,Or.inr (Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩)⟩

theorem gf (x y : ℝ) : g (f x y) (f y x) = x := by
  rcases le_total y x with h|h
  · obtain ⟨le,k⟩ := f_spec h
    obtain ⟨_,l⟩ := g_spec le
    unfold fan at k l; grind -ring
  obtain ⟨le,k⟩ := f_spec h
  obtain ⟨_,l⟩ := g_spec le
  unfold fan at k l; grind -ring

theorem fg (x y : ℝ) : f (g x y) (g y x) = x := by
  rcases le_total y x with h|h
  · obtain ⟨le,k⟩ := g_spec h
    obtain ⟨_,l⟩ := f_spec le
    unfold fan at k l; grind -ring
  obtain ⟨le,k⟩ := g_spec h
  obtain ⟨_,l⟩ := f_spec le
  unfold fan at k l; grind -ring

def E : P ≃ₜ P where
  toFun p := ((f (p.1-1) (p.2.1-1)+1)/2,(f (p.2.1-1) (p.1-1)+1)/2,p.2.2)
  invFun p := (g (2*p.1-1) (2*p.2.1-1)+1,g (2*p.2.1-1) (2*p.1-1)+1,p.2.2)
  left_inv := by
    rintro ⟨x,y,z⟩
    have e (u : ℝ) : 2*((u+1)/2)-1 = u := by ring
    simp [e,gf]
  right_inv := by
    rintro ⟨x,y,z⟩
    simp [fg]
  continuous_toFun := by
    have a : Continuous (fun p : P => p.1 - 1) := by fun_prop
    have b : Continuous (fun p : P => p.2.1 - 1) := by fun_prop
    exact (((cf a b).add continuous_const).div_const _).prodMk
      ((((cf b a).add continuous_const).div_const _).prodMk (by fun_prop))
  continuous_invFun := by
    have a : Continuous (fun p : P => 2*p.1 - 1) := by fun_prop
    have b : Continuous (fun p : P => 2*p.2.1 - 1) := by fun_prop
    exact ((cg a b).add continuous_const).prodMk
      (((cg b a).add continuous_const).prodMk (by fun_prop))

end Fedorov.Tricube
