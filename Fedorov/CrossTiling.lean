module

public import Fedorov.Radial

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Semi
open Set Topology

def res (a : V) := (a.1-a.2.1+9*a.2.2)%18

def four (a : V) : V := (4*a.1,4*a.2.1,4*a.2.2)

def L (l : V) := ∃ a : V, res a = 0 ∧ l = four a

def allowed (a : V) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ 8 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 8 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1 ∧
  (a.1 = 0 ∨ a.2.1 = 0) ∧ (a.1 = 0 ∨ a.2.2 = 0) ∧ (a.2.1 = 0 ∨ a.2.2 = 0)

def base (x : P) : V := (⌊x.1/4⌋,⌊x.2.1/4⌋,⌊x.2.2/4⌋)

theorem rep (a : V) : ∃ b, allowed b ∧ res b = res a := by
  let r := res a
  have hr : 0 ≤ r ∧ r < 18 := by unfold r res; omega
  by_cases h : r ≤ 8
  · exact ⟨(r,0,0),by simp [allowed]; omega,by simp [res]; unfold r res at *; omega⟩
  by_cases h' : r = 9
  · exact ⟨(0,0,1),by norm_num [allowed],by change 9 = r; omega⟩
  · refine ⟨(0,18-r,0),by simp [allowed]; omega,?_⟩
    change (0-(18-r)+9*0)%18 = r
    omega

set_option maxHeartbeats 1500000 in
theorem rep_unique {a b} (ha : allowed a) (hb : allowed b) (he : res a = res b) : a = b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨i,j,k⟩
  simp only [allowed,res,Prod.mk.injEq] at *
  omega

theorem base_shift (x : P) (a : V) : base (x - pt (four a)) = base x - a := by
  have e (y : ℝ) (i : ℤ) : ⌊(y - 4*i)/4⌋ = ⌊y/4⌋ - i := by
    rw [show (y-4*i)/4 = y/4-i by ring,Int.floor_sub_intCast]
  simp [base,pt,four,e]; rfl

theorem base_mem {x} (h : allowed (base x)) : x ∈ K := by
  have rule (y : ℝ) (m : ℤ) (lo : 0 ≤ ⌊y/4⌋) (hi : ⌊y/4⌋ ≤ m) :
      0 ≤ y ∧ y ≤ 4*((m:ℝ)+1) ∧ (⌊y/4⌋ = 0 → y ≤ 4) := by
    have t := Int.floor_le (y/4)
    have u := Int.lt_floor_add_one (y/4)
    have a : (0:ℝ) ≤ ⌊y / 4⌋ := by exact_mod_cast lo
    have b : (⌊y / 4⌋:ℝ) ≤ m := by exact_mod_cast hi
    refine ⟨by linarith,by linarith,?_⟩
    intro ht; rw [ht,Int.cast_zero] at u; linarith
  obtain ⟨x₀,x₁,y₀,y₁,z₀,z₁,xy,xz,yz⟩ := h
  obtain ⟨a,b,c⟩ := rule x.1 8 x₀ x₁
  obtain ⟨d,e,f⟩ := rule x.2.1 8 y₀ y₁
  obtain ⟨g,i,j⟩ := rule x.2.2 1 z₀ z₁
  norm_num at b e i
  exact inK.mpr ⟨a,b,d,e,g,i,xy.imp c f,xz.imp c j,yz.imp f j⟩

theorem int_base {x} (h : x ∈ interior K) : allowed (base x) := by
  have rule (y : ℝ) (m : ℤ) (lo : 0 < y) (hi : y < 4*((m:ℝ)+1)) :
      0 ≤ ⌊y/4⌋ ∧ ⌊y/4⌋ ≤ m ∧ (y < 4 → ⌊y/4⌋ = 0) := by
    have l := Int.floor_nonneg.mpr (by linarith : 0 ≤ y/4)
    have a : (⌊y/4⌋:ℝ) < (m:ℝ)+1 := by linarith [Int.floor_le (y/4)]
    norm_cast at a
    refine ⟨l,by omega,?_⟩
    intro hy
    have b : (⌊y/4⌋:ℝ) < 1 := by linarith [Int.floor_le (y/4)]
    norm_cast at b; omega
  obtain ⟨a,b,d,e,g,i,xy,xz,yz⟩ := intK.mp h
  obtain ⟨a₀,a₁,c⟩ := rule _ 8 a (by norm_num; exact b)
  obtain ⟨d₀,d₁,f⟩ := rule _ 8 d (by norm_num; exact e)
  obtain ⟨g₀,g₁,j⟩ := rule _ 1 g (by norm_num; exact i)
  exact ⟨a₀,a₁,d₀,d₁,g₀,g₁,xy.imp c f,xz.imp c j,yz.imp f j⟩

theorem tiles : Tiles L K := by
  constructor
  · intro x
    obtain ⟨b,hb,hr⟩ := rep (base x)
    refine ⟨four (base x-b),⟨_,?_,rfl⟩,base_mem ?_⟩
    · simp only [res,Prod.fst_sub,Prod.snd_sub] at hr ⊢
      omega
    · rw [base_shift,sub_sub_cancel]; exact hb
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have hx (u : V) (hu : x ∈ interior (translate (four u) K)) : allowed (base x-u) := by
      rw [← base_shift]
      apply int_base
      let S := (fun z => z + pt (four u)) ⁻¹' interior (translate (four u) K)
      have op : IsOpen S := isOpen_interior.preimage (continuous_id.add continuous_const)
      refine interior_maximal (t:=S) ?_ op (by simpa [S])
      intro z hz
      have hh : z + pt (four u) ∈ translate (four u) K := interior_subset hz
      simpa [translate] using hh
    have he : res (base x-a) = res (base x-b) := by
      simp only [res,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢; omega
    exact ne (congrArg four (sub_right_inj.mp (rep_unique (hx a h₁) (hx b h₂) he)))

/-- Full-rank sublattice certificate. All three coordinate directions have period 72. -/
theorem rank : L 0 ∧ (∀ a b, L a → L b → L (a-b)) ∧ ∀ v : V, L (72 • v) := by
  refine ⟨⟨0,by decide,by decide⟩,?_,?_⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a-b,?_,?_⟩
    · simp only [res,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢; omega
    · ext <;> simp [four,mul_sub]
  · rintro ⟨x,y,z⟩
    refine ⟨(18*x,18*y,18*z),?_,?_⟩
    · simp only [res]; omega
    · ext <;> simp [four] <;> ring

end Fedorov.Semi
