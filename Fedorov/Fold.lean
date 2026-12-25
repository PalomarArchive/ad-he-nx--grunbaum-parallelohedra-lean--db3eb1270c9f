module

public import Fedorov.Topology

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Elementary PL shelling move in barycentric coordinates. The two apices are
`o` and `n`, and the common facet is `s`. Collapse the two cones to the old
one, fixing the old side faces. This works for both triangles and tetrahedra. -/
noncomputable section
namespace Fedorov

structure Hinge where
  s : Bag
  o : V
  n : V
  ne : s.Nonempty
  ho : o ∉ s
  hn : n ∉ s
  apart : o ≠ n

namespace Hinge
variable (h : Hinge)

def old := insert h.o h.s
def new := insert h.n h.s
def both := insert h.o (insert h.n h.s)
def k : ℝ := h.s.card
def low (w : V → ℝ) : ℝ := h.s.inf' h.ne w

theorem kpos : 0 < h.k := by
  unfold k; exact_mod_cast Finset.card_pos.mpr h.ne

theorem low_le (w : V → ℝ) {v} (hv : v ∈ h.s) : h.low w ≤ w v :=
  Finset.inf'_le _ hv

theorem low_nn {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ h.low w :=
  Finset.le_inf' _ _ (fun i _ => hw i)

theorem low_add {u w : V → ℝ} {a : ℝ} (he : ∀ i ∈ h.s, u i = w i + a) :
    h.low u = h.low w + a := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_inf' h.ne w
  apply le_antisymm
  · rw [show h.low w = w i from e, ← he i hi]
    exact h.low_le _ hi
  · apply Finset.le_inf'
    intro j hj
    rw [he j hj]
    exact add_le_add_left (h.low_le w hj) _

def fold (w : V → ℝ) (i : V) : ℝ :=
  if i = h.o then w h.o + h.k * (h.low w / 2)
  else if i = h.n then 0
  else if i ∈ h.s then w i + (w h.n / h.k - h.low w / 2)
  else w i

@[simp] theorem fold_old (w : V → ℝ) : h.fold w h.o = w h.o + h.k * (h.low w / 2) := by
  simp [fold]

@[simp] theorem fold_new (w : V → ℝ) : h.fold w h.n = 0 := by
  simp [fold,h.apart.symm]

theorem fold_s (w : V → ℝ) {i} (hi : i ∈ h.s) :
    h.fold w i = w i + (w h.n / h.k - h.low w / 2) := by
  have a : i ≠ h.o := by rintro rfl; exact h.ho hi
  have b : i ≠ h.n := by rintro rfl; exact h.hn hi
  simp [fold,a,b,hi]

theorem low_fold (w : V → ℝ) : h.low (h.fold w) = w h.n / h.k + h.low w / 2 := by
  rw [h.low_add (fun i hi => h.fold_s w hi)]
  ring

theorem fold_id {w : V → ℝ} (hn : w h.n = 0) (hl : h.low w = 0) : h.fold w = w := by
  funext i
  unfold fold
  split_ifs with a b <;> simp_all

theorem fold_invariant {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hd : w h.o = 0 ∨ w h.n = 0) :
    min (h.fold w h.o / h.k) (h.low (h.fold w)) = h.low w / 2 := by
  rw [h.fold_old, h.low_fold, add_div, mul_div_cancel_left₀ _ h.kpos.ne']
  rcases hd with he|he
  · rw [he, zero_div, zero_add]
    exact min_eq_left (le_add_of_nonneg_left (div_nonneg (hw _) h.kpos.le))
  · rw [he, zero_div, zero_add]
    exact min_eq_right (le_add_of_nonneg_left (div_nonneg (hw _) h.kpos.le))

theorem fold_inj {w u : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (dw : w h.o = 0 ∨ w h.n = 0) (du : u h.o = 0 ∨ u h.n = 0)
    (e : h.fold w = h.fold u) : w = u := by
  have al := h.fold_invariant hw dw
  rw [e, h.fold_invariant hu du] at al
  have he := congrArg h.low e
  rw [h.low_fold,h.low_fold,al] at he
  have en : w h.n = u h.n := (div_left_inj' h.kpos.ne').mp (add_right_cancel he)
  funext i
  have f := congrFun e i
  by_cases a : i = h.o
  · subst i; rw [h.fold_old,h.fold_old,al] at f; exact add_right_cancel f
  by_cases b : i = h.n
  · subst i; exact en
  by_cases c : i ∈ h.s
  · rw [h.fold_s _ c,h.fold_s _ c,en,al] at f
    exact add_right_cancel f
  simpa [fold,a,b,c] using f

theorem sum_fold (w : V → ℝ) : ∑ i ∈ h.old, h.fold w i = ∑ i ∈ h.both, w i := by
  have hn := h.hn
  have ho : h.o ∉ insert h.n h.s := by simp [h.apart,h.ho]
  rw [old, both, Finset.sum_insert h.ho, Finset.sum_insert ho, Finset.sum_insert hn, h.fold_old]
  rw [Finset.sum_congr rfl (fun i hi => h.fold_s w hi), Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← k, mul_sub, mul_div_cancel₀ _ h.kpos.ne']
  ring

theorem fold_weights {w : V → ℝ} (hw : Weights h.both w) : Weights h.old (h.fold w) := by
  refine ⟨?_,?_,(h.sum_fold w).trans hw.one⟩
  · intro i
    by_cases a : i = h.o
    · subst i; rw [h.fold_old]
      exact add_nonneg (hw.nn _) (mul_nonneg h.kpos.le (div_nonneg (h.low_nn hw.nn) (by norm_num)))
    by_cases b : i = h.n
    · subst i; simp
    by_cases c : i ∈ h.s
    · rw [h.fold_s _ c]
      linarith [h.low_le w c, hw.nn i, div_nonneg (hw.nn h.n) h.kpos.le]
    simpa [fold,a,b,c] using hw.nn i
  · intro i hi
    simp only [old, Finset.mem_insert, not_or] at hi
    by_cases b : i = h.n
    · subst i; simp
    simpa [fold,hi.1,b,hi.2] using hw.off i (by simp [both,b,hi.1,hi.2])

theorem unfold_weights {u : V → ℝ} (hu : Weights h.old u) :
    ∃ w, (Weights h.old w ∨ Weights h.new w) ∧ h.fold w = u := by
  let m := h.low u
  let d := min (u h.o / h.k) m
  have hm : 0 ≤ m := h.low_nn hu.nn
  have hd : 0 ≤ d := le_min (div_nonneg (hu.nn _) h.kpos.le) hm
  have d₁ : h.k*d ≤ u h.o := by
    rw [mul_comm]
    exact (le_div_iff₀ h.kpos).mp (min_le_left _ _)
  have d₂ : d ≤ m := min_le_right _ _
  let w := fun i =>
    if i = h.o then u h.o - h.k*d else if i = h.n then h.k*(m-d)
    else if i ∈ h.s then u i + (2*d-m) else 0
  have wo : w h.o = u h.o - h.k*d := if_pos rfl
  have wn : w h.n = h.k*(m-d) := by simp [w,h.apart.symm]
  have ws : ∀ i ∈ h.s, w i = u i + (2*d-m) := by
    intro i hi
    have a : i ≠ h.o := by rintro rfl; exact h.ho hi
    have b : i ≠ h.n := by rintro rfl; exact h.hn hi
    simp [w,a,b,hi]
  have wl : h.low w / 2 = d := by rw [h.low_add ws]; unfold m; ring
  have e : h.fold w = u := by
    funext i
    by_cases a : i = h.o
    · subst i; rw [h.fold_old,wo,wl]; ring
    by_cases b : i = h.n
    · subst i; rw [h.fold_new,hu.off h.n (by simp [old,h.hn,h.apart.symm])]
    by_cases c : i ∈ h.s
    · rw [h.fold_s _ c,ws i c,wn,wl,mul_div_cancel_left₀ _ h.kpos.ne']; ring
    rw [hu.off i (by simp [old,a,c])]
    simp [fold,w,a,b,c]
  have nn : ∀ i, 0 ≤ w i := by
    intro i
    by_cases a : i = h.o
    · subst i; rw [wo]; exact sub_nonneg.mpr d₁
    by_cases b : i = h.n
    · subst i; rw [wn]; exact mul_nonneg h.kpos.le (sub_nonneg.mpr d₂)
    by_cases c : i ∈ h.s
    · rw [ws i c]; have hv : m ≤ u i := h.low_le _ c; linarith
    simp [w,a,b,c]
  have sum : ∑ i ∈ h.both, w i = 1 := by rw [← h.sum_fold, e,hu.one]
  have make : ∀ s : Bag, s ⊆ h.both → (∀ i, i ∉ s → w i = 0) → Weights s w :=
    fun s hs off => ⟨nn,off,(Finset.sum_subset hs (fun i _ => off i)).trans sum⟩
  refine ⟨w,?_,e⟩
  rcases le_total m (u h.o / h.k) with h₁|h₁
  · left; apply make _ (Finset.insert_subset_insert h.o (Finset.subset_insert _ _))
    intro i hi
    simp only [Finset.mem_insert,not_or] at hi
    simp [w,hi.1,hi.2,d,min_eq_right h₁]
  · right; apply make _ (by exact Finset.subset_insert _ _)
    intro i hi
    simp only [new,Finset.mem_insert,not_or] at hi
    simp [w,hi.1,hi.2,d,min_eq_left h₁,mul_div_cancel₀ _ h.kpos.ne']

end Hinge
end Fedorov
