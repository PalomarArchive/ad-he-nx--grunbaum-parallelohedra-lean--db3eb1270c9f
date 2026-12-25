module

public import Fedorov.CrossTiling

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Semi
open Set Topology

/-- A rectangle in one coordinate plane, in fine-grid lengths. -/
structure Panel where
  o : Order
  p : V
  w : ℕ
  h : ℕ
  deriving DecidableEq, Repr

def Panel.area (s : Panel) := {x : P |
  let a := s.o.rev.run (x-pt s.p)
  0 ≤ a.1 ∧ a.1 ≤ s.w ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ s.h ∧ a.2.2 = 0}

theorem Panel.area_iff {s : Panel} {x} :
    x ∈ s.area ↔ ∃ a b : ℝ, 0 ≤ a ∧ a ≤ s.w ∧ 0 ≤ b ∧ b ≤ s.h ∧
        x = pt s.p + s.o.run (a,b,0) := by
  constructor
  · intro hx
    let r := s.o.rev.run (x-pt s.p)
    have h : 0 ≤ r.1 ∧ r.1 ≤ s.w ∧ 0 ≤ r.2.1 ∧ r.2.1 ≤ s.h ∧ r.2.2 = 0 := hx
    refine ⟨_,_,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    rw [← h.2.2.2.2,show (r.1,r.2.1,r.2.2) = r from rfl]
    simp [r]
  · rintro ⟨a,b,ha,ha',hb,hb',rfl⟩
    simp [area,ha,ha',hb,hb']

/-- The five rectangles normal to each axis. -/
def panels : List Panel := [
  ⟨.yzx,(0,0,0),36,4⟩, ⟨.yzx,(0,0,4),4,4⟩,
  ⟨.yzx,(4,4,0),32,4⟩, ⟨.yzx,(4,0,4),4,4⟩, ⟨.yzx,(36,0,0),4,4⟩,
  ⟨.xzy,(0,0,0),36,4⟩, ⟨.xzy,(0,0,4),4,4⟩,
  ⟨.xzy,(4,4,0),32,4⟩, ⟨.xzy,(0,4,4),4,4⟩, ⟨.xzy,(0,36,0),4,4⟩,
  ⟨.xyz,(0,0,0),36,4⟩, ⟨.xyz,(0,4,0),4,32⟩,
  ⟨.xyz,(4,0,4),32,4⟩, ⟨.xyz,(0,4,4),4,32⟩, ⟨.xyz,(0,0,8),4,4⟩]

set_option maxHeartbeats 2400000 in
theorem panel_boundary {x : P} : x ∈ frontier K ↔ ∃ r ∈ panels, x ∈ r.area := by
  rw [frontier,compact.isClosed.closure_eq,Set.mem_diff,inK,intK]
  conv_rhs =>
    simp only [panels,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
      exists_eq_left,Panel.area,mem_setOf_eq,pt,Prod.fst_sub,Prod.snd_sub,Order.rev,Order.run]
    norm_num [sub_eq_zero]
  simp only [not_and_or,not_or,not_lt]
  constructor <;> intro hx <;> grind -ring (splits := 60)

def Panel.part (s : Panel) (r i j : ℕ) : Panel :=
  ⟨s.o, s.p + s.o.run ((r:ℤ)*i,(r:ℤ)*j,0), r,r⟩

theorem pt_run (o : Order) (v : V) : pt (o.run v) = o.run (pt v) := by cases o <;> rfl

theorem part_area {s : Panel} {r i j : ℕ} {x} :
    x ∈ (s.part r i j).area ↔ ∃ a b : ℝ, 0 ≤ a ∧ a ≤ r ∧ 0 ≤ b ∧ b ≤ r ∧
        x = pt s.p + s.o.run (r*i+a,r*j+b,0) := by
  simp only [Panel.area_iff,Panel.part,pt_add,pt_run,add_assoc, ← Order.add]
  simp [pt,Prod.mk_add_mk]

private theorem split_interval {x : ℝ} {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    0 ≤ x ∧ x ≤ a*n ↔ ∃ i : ℕ, i < n ∧ ∃ y : ℝ, 0 ≤ y ∧ y ≤ a ∧ x = a*i+y := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  constructor
  · rintro ⟨hx,h⟩
    rcases h.eq_or_lt with he|hl
    · have eq : ((n-1:ℕ):ℝ) = n-1 := by rw [Nat.cast_sub (by omega)]; simp
      exact ⟨n-1,by omega,a,hp.le,le_rfl,by rw [eq,he]; ring⟩
    let i := ⌊x / a⌋₊
    have i₁ : (i:ℝ) ≤ x / a := Nat.floor_le (div_nonneg hx hp.le)
    have i₂ : x / a < (i:ℝ) + 1 := Nat.lt_floor_add_one _
    have h₁ := (le_div_iff₀ hp).mp i₁
    have h₂ := (div_lt_iff₀ hp).mp i₂
    have i₃ : (i:ℝ) < n := i₁.trans_lt ((div_lt_iff₀ hp).mpr (by rwa [mul_comm]))
    exact ⟨i,by exact_mod_cast i₃,x-a*i,by linarith,by linarith,by ring⟩
  · rintro ⟨i,hi,y,hy,hy',rfl⟩
    have hl : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
    exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_left hl hp.le]⟩

def Panel.pieces (s : Panel) (r : ℕ) :=
  (List.range (s.w/r)).flatMap fun i => (List.range (s.h/r)).map fun j => s.part r i j

def Panel.divides (s : Panel) (r : ℕ) :=
  0 < s.w/r ∧ 0 < s.h/r ∧ s.w = r*(s.w/r) ∧ s.h = r*(s.h/r)

instance (s r) : Decidable (Panel.divides s r) := by unfold Panel.divides; infer_instance

theorem cut {s : Panel} {r : ℕ} (hr : 0 < r) (ht : s.divides r) {x} :
    x ∈ s.area ↔ ∃ z ∈ s.pieces r, x ∈ z.area := by
  obtain ⟨w,h,ew,eh⟩ := ht
  have horizontal (a : ℝ) : 0 ≤ a ∧ a ≤ s.w ↔
      ∃ i : ℕ, i < s.w/r ∧ ∃ y : ℝ, 0 ≤ y ∧ y ≤ r ∧ a = r*i+y := by
    conv_lhs => rw [ew,Nat.cast_mul]
    exact split_interval hr w
  have vertical (a : ℝ) : 0 ≤ a ∧ a ≤ s.h ↔
      ∃ i : ℕ, i < s.h/r ∧ ∃ y : ℝ, 0 ≤ y ∧ y ≤ r ∧ a = r*i+y := by
    conv_lhs => rw [eh,Nat.cast_mul]
    exact split_interval hr h
  rw [Panel.area_iff]
  constructor
  · rintro ⟨a,b,a₀,a₁,b₀,b₁,he⟩
    obtain ⟨i,hi,u,hu,hu',rfl⟩ := (horizontal a).mp ⟨a₀,a₁⟩
    obtain ⟨j,hj,v,hv,hv',rfl⟩ := (vertical b).mp ⟨b₀,b₁⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩,part_area.mpr ⟨u,v,hu,hu',hv,hv',he⟩⟩
  · rintro ⟨z,hz,hx⟩
    obtain ⟨i,hi,hij⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hij
    obtain ⟨u,v,hu,hu',hv,hv',he⟩ := part_area.mp hx
    obtain ⟨a,b⟩ := (horizontal _).mpr ⟨i,List.mem_range.mp hi,u,hu,hu',rfl⟩
    obtain ⟨c,d⟩ := (vertical _).mpr ⟨j,List.mem_range.mp hj,v,hv,hv',rfl⟩
    exact ⟨_,_,a,b,c,d,he⟩

def squares := panels.flatMap fun p => p.pieces 4

theorem square_boundary {x} : x ∈ frontier K ↔ ∃ r ∈ squares, x ∈ r.area := by
  have div : ∀ s ∈ panels, s.divides 4 := by decide +kernel
  rw [panel_boundary]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨p,hp,he⟩ := (cut (by decide : 0 < 4) (div s hs)).mp hx
    exact ⟨p,List.mem_flatMap.mpr ⟨s,hs,hp⟩,he⟩
  · rintro ⟨p,hp,hx⟩
    obtain ⟨s,hs,hmem⟩ := List.mem_flatMap.mp hp
    exact ⟨s,hs,(cut (by decide : 0 < 4) (div s hs)).mpr ⟨p,hmem,hx⟩⟩

end Fedorov.Semi
