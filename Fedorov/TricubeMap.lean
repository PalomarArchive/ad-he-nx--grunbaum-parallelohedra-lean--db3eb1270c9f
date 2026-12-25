module

public import Fedorov.Prism
public import Fedorov.PrismMap
public import Fedorov.Fine

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Identification of the prism facets with unions of grid squares. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology
open Semi (Panel half halves)

def K := {p : P | p.1 ∈ Icc (0:ℝ) 2 ∧ p.2.1 ∈ Icc (0:ℝ) 2 ∧
  p.2.2 ∈ Icc (0:ℝ) 1 ∧ (p.1 ≤ 1 ∨ p.2.1 ≤ 1)}

def panels (i : Side) : List Panel :=
  match i.val with
  | 0 => [⟨.yzx,(0,1,0),1,1⟩,⟨.yzx,(0,0,0),1,1⟩]
  | 1 => [⟨.yzx,(1,1,0),1,1⟩]
  | 2 => [⟨.yzx,(2,0,0),1,1⟩]
  | 3 => [⟨.xzy,(1,0,0),1,1⟩,⟨.xzy,(0,0,0),1,1⟩]
  | 4 => [⟨.xzy,(1,1,0),1,1⟩]
  | 5 => [⟨.xzy,(0,2,0),1,1⟩]
  | 6 => [⟨.xyz,(1,0,0),1,1⟩,⟨.xyz,(0,0,0),1,1⟩,⟨.xyz,(0,1,0),1,1⟩]
  | _ => [⟨.xyz,(1,0,1),1,1⟩,⟨.xyz,(0,0,1),1,1⟩,⟨.xyz,(0,1,1),1,1⟩]

def B (i : Side) := {x : P | ∃ s ∈ panels i, x ∈ s.area}

def relates (p q : P) :=
  p.2.2 = q.2.2 ∧
  ((p.2.1 ≤ p.1 ∧ fan (p.1-1) (p.2.1-1) (2*q.1-1) (2*q.2.1-1)) ∨
   (p.1 ≤ p.2.1 ∧ fan (p.2.1-1) (p.1-1) (2*q.2.1-1) (2*q.1-1)))

theorem relates_E (p : P) : relates p (E p) := by
  have e (a : ℝ) : 2*((a+1)/2)-1 = a := by ring
  have h₁ : 2*(E p).1-1 = f (p.1-1) (p.2.1-1) := e _
  have h₂ : 2*(E p).2.1-1 = f (p.2.1-1) (p.1-1) := e _
  unfold relates
  rw [h₁,h₂]
  rcases le_total p.2.1 p.1 with h|h
  · exact ⟨rfl,Or.inl ⟨h,(f_spec (sub_le_sub h (le_refl 1))).2⟩⟩
  exact ⟨rfl,Or.inr ⟨h,(f_spec (sub_le_sub h (le_refl 1))).2⟩⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem E_body : E '' poly .prism = K := by
  rw [prism_eq]
  ext q
  obtain ⟨p,rfl⟩ := E.surjective q
  rw [show ∀ R : Set P, E p ∈ E '' R ↔ p ∈ R from fun R => by simp]
  have h := relates_E p
  generalize E p = q at *
  simp only [solidPrism,K,mem_setOf_eq,mem_Icc,relates,fan,mul_sub] at h ⊢
  grind -ring (splits := 50)

theorem E_faces (i : Side) : E '' A i = B i := by
  ext q
  obtain ⟨p,rfl⟩ := E.surjective q
  rw [show ∀ R : Set P, E p ∈ E '' R ↔ p ∈ R from fun R => by simp]
  have h := relates_E p
  generalize E p = q at *
  change p ∈ poly .prism ∩ (cap i).wall ↔ _
  rw [prism_eq]
  simp only [relates,fan,mul_sub] at h
  fin_cases i <;>
    norm_num [B,panels,Panel.area,Order.rev,Order.run,solidPrism,cap,Cap.wall,plane,lin,pt,
      or_and_right,exists_or,sub_eq_zero] <;> grind -ring (splits := 60)

theorem front : frontier K = ⋃ i, B i := by
  rw [← E_body,← E.image_frontier,prism_atlas.cover]
  simp only [Finset.mem_univ,iUnion_true,image_iUnion,E_faces]

end Fedorov.Tricube
