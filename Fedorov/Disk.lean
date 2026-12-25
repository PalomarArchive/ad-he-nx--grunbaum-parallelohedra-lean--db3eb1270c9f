module

public import Fedorov.Shell

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov
open Set Topology

abbrev D2 := ℝ × ℝ
abbrev Disk := ↥(Metric.closedBall (0:D2) 1)
def IsDisk (A : Set P) := Nonempty (A ≃ₜ Disk)

private def D : Set D2 := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

private theorem D_disk : Nonempty (D ≃ₜ Disk) := by
  have hc : Convex ℝ D := by
    rintro x ⟨x₁,x₂,x₃⟩ y ⟨y₁,y₂,y₃⟩ a b ha hb he
    simp only [D,mem_setOf_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha x₁) (mul_nonneg hb y₁),
      add_nonneg (mul_nonneg ha x₂) (mul_nonneg hb y₂),by
        linarith [mul_le_mul_of_nonneg_left x₃ ha,mul_le_mul_of_nonneg_left y₃ hb]⟩
  have ho : IsOpen {p : D2 | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hi : (interior D).Nonempty :=
    ⟨(1/4,1/4),interior_maximal (s:=D) (t:={p : D2 | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1}) (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩) ho (by norm_num)⟩
  have hcl : IsClosed D :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hb : Bornology.IsBounded D := by
    apply (Metric.isBounded_closedBall (x:=(0:D2)) (r:=1)).subset
    rintro p ⟨h₁,h₂,h₃⟩
    rw [Metric.mem_closedBall,dist_zero_right, Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h₁, abs_of_nonneg h₂,max_le_iff]
    constructor <;> linarith
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  rw [hcl.closure_eq] at h
  exact ⟨(e.image D).trans (Homeomorph.setCongr h)⟩

theorem triangle_disk {s : Bag} (hr : Regular s) (h : s.card = 3) : IsDisk (region s) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp h
  let f := fun x => (hat x a,hat x b)
  have he {x} (hx : x ∈ region {a,b,c}) :
      hat x a + (hat x b + hat x c) = 1 := by
    simpa [ab,ac,bc] using (reconstruct hx).1.one
  have hb : BijOn f (region {a,b,c}) D := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact ⟨hat_nn x a,hat_nn x b,by linarith [he hx,hat_nn x c]⟩
    · intro x hx y hy eq
      obtain ⟨ea,eb⟩ := Prod.mk.inj eq
      apply hat_injective
      funext i
      by_cases ia : i = a
      · exact ia.symm ▸ ea
      by_cases ib : i = b
      · exact ib.symm ▸ eb
      by_cases ic : i = c
      · subst i; linarith [he hx,he hy]
      have hn : i ∉ ({a,b,c} : Bag) := by simp [ia,ib,ic]
      rw [hx i hn,hy i hn]
    · rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
      change 0 ≤ x at hx
      change 0 ≤ y at hy
      change x+y ≤ 1 at hxy
      let w := fun i : V => if i = a then x else if i = b then y else if i = c then 1-x-y else 0
      have hw : Weights {a,b,c} w := by
        refine ⟨?_,?_,?_⟩
        · intro i; unfold w; split_ifs <;> linarith
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hi
          simp [w,hi.1,hi.2.1,hi.2.2]
        · simp [w,ab,ac,bc,ab.symm,ac.symm,bc.symm]
      refine ⟨bary {a,b,c} w,?_,?_⟩
      · intro i hi; rw [hr w hw, hw.off i hi]
      · simp [f,hr w hw,w,ab.symm]
  obtain ⟨u⟩ := compact_equiv (compact_region hr) ((continuous_hat a).prodMk (continuous_hat b)) hb
  obtain ⟨v⟩ := D_disk
  exact ⟨u.trans v⟩

theorem shell_disk {T : List Bag} (reg : ∀ s ∈ T, Regular s) (size : ∀ s ∈ T, s.card = 3)
    (hp : peels T.reverse) : IsDisk (carrier T) := by
  have e : carrier T = carrier T.reverse := by ext; simp [carrier]
  rw [e]
  apply shell _ _ hp
  · simpa using reg
  · intro s hs
    have h := List.mem_reverse.mp hs
    exact triangle_disk (reg s h) (size s h)

end Fedorov
