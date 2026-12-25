module

public import Mathlib.Topology.Order.Lattice
public import Fedorov.Fold

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov
open Set Topology

theorem compact_carrier {T : List Bag} (reg : ∀ s ∈ T, Regular s) : IsCompact (carrier T) := by
  induction T with
  | nil => simp [carrier]
  | cons s T ih =>
    rw [carrier_cons]
    simp only [List.forall_mem_cons] at reg
    exact (compact_region reg.1).union (ih reg.2)

theorem hat_injective : Function.Injective hat := by
  intro x y he
  obtain ⟨t,ht⟩ := exists_region x
  have hy : y ∈ region t.bag := by intro i hi; rw [← he]; exact ht i hi
  exact (reconstruct ht).2.symm.trans ((congrArg (bary t.bag) he).trans (reconstruct hy).2)

theorem compact_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} {t : Set Y} {f : X → Y} (hs : IsCompact s) (hf : Continuous f)
    (hb : BijOn f s t) : Nonempty (s ≃ₜ t) := by
  letI := isCompact_iff_compactSpace.mp hs
  have hc : Continuous (hb.equiv f) :=
    (hf.comp continuous_subtype_val).subtype_mk (fun x => hb.mapsTo x.property)
  exact ⟨hc.homeoOfEquivCompactToT2⟩

namespace Hinge
variable (h : Hinge)

def collapse (x : P) := x + (bary h.both (h.fold (hat x)) - bary h.both (hat x))

theorem cont : Continuous h.collapse := by
  have hl : Continuous (fun x => h.low (hat x)) :=
    Continuous.finset_inf'_apply (f:=fun i x => hat x i) h.ne (fun i _ => continuous_hat i)
  have hc (i : V) : Continuous (fun x => h.fold (hat x) i) := by
    unfold fold
    by_cases a : i = h.o
    · simp only [if_pos a]; fun_prop
    by_cases b : i = h.n
    · simp only [if_neg a,if_pos b]; fun_prop
    by_cases c : i ∈ h.s
    · simp only [if_neg a,if_neg b,if_pos c]; fun_prop
    simp only [if_neg a,if_neg b,if_neg c]; fun_prop
  unfold collapse bary
  fun_prop

theorem of_both (hr : Regular h.old) {x : P} (hx : x ∈ region h.both) :
    h.collapse x ∈ region h.old ∧ hat (h.collapse x) = h.fold (hat x) := by
  obtain ⟨hw,he⟩ := reconstruct hx
  have ht := h.fold_weights hw
  have hb : bary h.both (h.fold (hat x)) = bary h.old (h.fold (hat x)) :=
    (Finset.sum_subset (show h.old ⊆ h.both from
      Finset.insert_subset_insert _ (Finset.subset_insert _ _))
        (fun i _ hi => by rw [ht.off i hi,zero_smul])).symm
  have hh : hat (h.collapse x) = h.fold (hat x) := by
    rw [collapse,he,hb,add_sub_cancel,hr _ ht]
  exact ⟨fun i hi => by rw [hh,ht.off i hi],hh⟩

theorem fixed {r : Bag} (a : h.n ∉ r) (b : ¬ h.s ⊆ r) {x : P} (hx : x ∈ region r) :
    h.collapse x = x ∧ h.fold (hat x) = hat x := by
  obtain ⟨i,hi,hr⟩ := Finset.not_subset.mp b
  have hl := h.low_le (hat x) hi
  rw [hx i hr] at hl
  have he := h.fold_id (hx _ a) (le_antisymm hl (h.low_nn (hat_nn x)))
  exact ⟨by simp [collapse,he],he⟩

theorem attach (hr : Regular h.old) (hn : Regular h.new)
    {T : List Bag} (rest : ∀ r ∈ T, h.n ∉ r ∧ ¬ h.s ⊆ r) (reg : ∀ r ∈ T, Regular r) :
    Nonempty (carrier (h.new::h.old::T) ≃ₜ carrier (h.old::T)) := by
  have subo : h.old ⊆ h.both := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
  have subn : h.new ⊆ h.both := Finset.subset_insert _ _
  have aux : ∀ x ∈ carrier (h.new::h.old::T), h.collapse x ∈ carrier (h.old::T) ∧
      hat (h.collapse x) = h.fold (hat x) ∧ (hat x h.o = 0 ∨ hat x h.n = 0) := by
    intro x hx
    rw [carrier_cons,carrier_cons] at hx
    rw [carrier_cons]
    rcases hx with hx | hx | ⟨r,hmem,hx⟩
    · have h1 := h.of_both hr (region_mono subn hx)
      exact ⟨Or.inl h1.1,h1.2,Or.inl (hx _ (by simp [new,h.apart,h.ho]))⟩
    · have h1 := h.of_both hr (region_mono subo hx)
      exact ⟨Or.inl h1.1,h1.2,Or.inr (hx _ (by simp [old,h.apart.symm,h.hn]))⟩
    · obtain ⟨a,b⟩ := rest r hmem
      obtain ⟨h1,h2⟩ := h.fixed a b hx
      rw [h1,h2]
      exact ⟨Or.inr ⟨r,hmem,hx⟩,rfl,Or.inr (hx _ a)⟩
  apply compact_equiv (f:=h.collapse) (compact_carrier (by simp [hn,hr]; exact reg)) h.cont
  refine ⟨fun x hx => (aux x hx).1,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨_,x1,x2⟩ := aux x hx
    obtain ⟨_,y1,y2⟩ := aux y hy
    exact hat_injective (h.fold_inj (hat_nn x) (hat_nn y) x2 y2
      (x1.symm.trans ((congrArg hat e).trans y1)))
  · intro y hy
    rw [carrier_cons] at hy
    rcases hy with hy|⟨r,hr',yr⟩
    · obtain ⟨w,hw,he⟩ := h.unfold_weights (reconstruct hy).1
      have pre : ∀ s ∈ [h.old,h.new], Weights s w →
          ∃ x ∈ carrier (h.new::h.old::T), h.collapse x = y := by
        intro s hs hw
        have rr : Regular s := by simp at hs; rcases hs with rfl|rfl <;> assumption
        have eh := rr w hw
        have hx : bary s w ∈ carrier (h.new::h.old::T) := by
          refine ⟨s,by simp at hs ⊢; tauto,fun i hi => ?_⟩
          rw [eh, hw.off i hi]
        exact ⟨_,hx,hat_injective (by rw [(aux _ hx).2.1,eh,he])⟩
      rcases hw with hw|hw
      · exact pre _ (by simp : h.old ∈ [h.old,h.new]) hw
      · exact pre _ (by simp : h.new ∈ [h.old,h.new]) hw
    · obtain ⟨a,b⟩ := rest r hr'
      exact ⟨y,⟨r,by simp [hr'],yr⟩,(h.fixed a b yr).1⟩

end Hinge

def removable (t u : Bag) (T : List Bag) : Prop :=
  ∃ o ∈ u, ∃ n ∈ t, let s := u.erase o
    s.Nonempty ∧ n ∉ s ∧ o ≠ n ∧ t = insert n s ∧ ∀ r ∈ T, n ∉ r ∧ ¬ s ⊆ r

instance (t u : Bag) (T : List Bag) : Decidable (removable t u T) := by
  unfold removable; dsimp; infer_instance

def peels : List Bag → Bool
  | [] => false
  | [_] => true
  | t::u::T => decide (removable t u T) && peels (u::T)

theorem peel_step {t u : Bag} {T : List Bag} (hr : ∀ s ∈ t::u::T, Regular s)
    (hm : removable t u T) : Nonempty (carrier (t::u::T) ≃ₜ carrier (u::T)) := by
  obtain ⟨o,ho,n,_,hne,hn,ha,ht,hr'⟩ := hm
  let h : Hinge := ⟨u.erase o,o,n,hne,Finset.notMem_erase _ _,hn,ha⟩
  have e1 : h.old = u := Finset.insert_erase ho
  have e2 : h.new = t := ht.symm
  simp only [List.forall_mem_cons] at hr
  have hh := h.attach (by rw [e1]; exact hr.2.1) (by rw [e2]; exact hr.1) hr' hr.2.2
  rwa [e1,e2] at hh

theorem shell {X : Type} [TopologicalSpace X] {T : List Bag} (reg : ∀ s ∈ T, Regular s)
    (base : ∀ s ∈ T, Nonempty (region s ≃ₜ X)) (hp : peels T) :
    Nonempty (carrier T ≃ₜ X) := by
  induction T using peels.induct with
  | case1 => simp [peels] at hp
  | case2 s =>
    have e : carrier [s] = region s := by ext; simp [carrier]
    rw [e]; exact base _ (by simp)
  | case3 t u T ih =>
    simp only [peels,Bool.and_eq_true,decide_eq_true_eq] at hp
    obtain ⟨f⟩ := peel_step reg hp.1
    obtain ⟨g⟩ := ih (fun s hs => reg s (List.mem_cons_of_mem _ hs))
      (fun s hs => base s (List.mem_cons_of_mem _ hs)) hp.2
    exact ⟨f.trans g⟩

theorem shell_ball {T : List Cell} (hp : peels (T.map Cell.bag).reverse) :
    Ball3 (carrier (T.map Cell.bag)) := by
  have e : carrier (T.map Cell.bag) = carrier (T.map Cell.bag).reverse := by
    ext; simp [carrier]
  rw [e]
  apply shell _ _ hp
  · intro s hs
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact c.reg
  · intro s hs
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    exact c.ball

end Fedorov
