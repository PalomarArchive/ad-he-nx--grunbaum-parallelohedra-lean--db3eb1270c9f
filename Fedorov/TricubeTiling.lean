module

public import Fedorov.TricubeMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Three fundamental cubes, one for each residue of x+2y modulo 3. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology

def base (x : P) : V := (⌊x.1⌋,⌊x.2.1⌋,⌊x.2.2⌋)
def allowed (a : V) := 0 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 1 ∧
  a.2.2 = 0 ∧ (a.1 = 0 ∨ a.2.1 = 0)
def res (a : V) := (a.1+2*a.2.1)%3
def L (l : V) := res l = 0

theorem rank : FullRank L := by
  refine ⟨by simp [L,res],?_,3,by decide,?_⟩
  · intro a b ha hb
    simp only [L,res,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢
    omega
  · rintro ⟨x,y,z⟩
    simp [L,res]
    omega

theorem rep (a : V) : ∃ b, allowed b ∧ res b = res a := by
  have hr : 0 ≤ res a ∧ res a < 3 := by unfold res; omega
  by_cases h : res a = 0
  · exact ⟨(0,0,0),by simp [allowed],h.symm⟩
  by_cases k : res a = 1
  · exact ⟨(1,0,0),by simp [allowed],k.symm⟩
  exact ⟨(0,1,0),by simp [allowed],show 2 = res a by omega⟩

theorem rep_unique {a b} (ha : allowed a) (hb : allowed b) (he : res a = res b) : a = b := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨i,j,k⟩
  simp only [allowed,res,Prod.mk.injEq] at *
  obtain ⟨x₀,x₁,y₀,y₁,rfl,h⟩ := ha
  obtain ⟨i₀,i₁,j₀,j₁,rfl,k⟩ := hb
  interval_cases x <;> interval_cases y <;> interval_cases i <;> interval_cases j <;> norm_num at *

theorem base_shift (x : P) (a : V) : base (x - pt a) = base x - a := by
  simp [base,pt,Int.floor_sub_intCast]; rfl

theorem base_mem {x} (h : allowed (base x)) : x ∈ K := by
  have rule (y : ℝ) (lo : 0 ≤ ⌊y⌋) (hi : ⌊y⌋ ≤ 1) :
      y ∈ Icc (0:ℝ) 2 ∧ (⌊y⌋ = 0 → y ≤ 1) := by
    have u := Int.lt_floor_add_one y
    have b : (⌊y⌋:ℝ) ≤ 1 := by exact_mod_cast hi
    refine ⟨⟨Int.floor_nonneg.mp lo,by linarith⟩,?_⟩
    intro ht; rw [ht,Int.cast_zero] at u; linarith
  obtain ⟨x₀,x₁,y₀,y₁,z,xy⟩ := h
  obtain ⟨a,c⟩ := rule x.1 x₀ x₁
  obtain ⟨b,d⟩ := rule x.2.1 y₀ y₁
  change ⌊x.2.2⌋ = 0 at z
  exact ⟨a,b,⟨Int.floor_nonneg.mp z.ge,(rule _ z.ge (by omega)).2 z⟩,xy.imp c d⟩

theorem int_base {x} (h : x ∈ interior K) : allowed (base x) := by
  have hcl := segment_subset_closure_openSegment (left_mem_segment ℝ x (x+(1,1,1)))
  obtain ⟨y,hy,r,s,_,hs,eq,ex⟩ := mem_closure_iff.mp hcl _ isOpen_interior h
  rw [smul_add,← add_assoc,← add_smul,eq,one_smul] at ex
  have hk : y ∈ K := interior_subset hy
  rw [← ex] at hk
  have old := interior_subset h
  simp only [K,mem_setOf_eq,mem_Icc,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one] at hk old
  have rule (y : ℝ) (lo : 0 ≤ y) (hi : y+s ≤ 2) :
      0 ≤ ⌊y⌋ ∧ ⌊y⌋ ≤ 1 ∧ (y+s ≤ 1 → ⌊y⌋ = 0) := by
    have l := Int.floor_nonneg.mpr lo
    have a : (⌊y⌋:ℝ) < 2 := by linarith [Int.floor_le y]
    norm_cast at a
    refine ⟨l,by omega,?_⟩
    intro hy
    have b : (⌊y⌋:ℝ) < 1 := by linarith [Int.floor_le y]
    norm_cast at b; omega
  obtain ⟨⟨_,x₁⟩,⟨_,y₁⟩,⟨_,z₁⟩,xy⟩ := hk
  obtain ⟨a,b,c⟩ := rule _ old.1.1 x₁
  obtain ⟨d,e,f⟩ := rule _ old.2.1.1 y₁
  exact ⟨a,b,d,e,(rule _ old.2.2.1.1 (by linarith)).2.2 z₁,xy.imp c f⟩

theorem tiles : Tiles L K := by
  constructor
  · intro x
    obtain ⟨b,hb,hr⟩ := rep (base x)
    refine ⟨base x-b,?_,base_mem ?_⟩
    · simp only [L,res,Prod.fst_sub,Prod.snd_sub] at hr ⊢
      omega
    · rw [base_shift,sub_sub_cancel]; exact hb
  · intro a b ha hb ne
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have hx (u : V) (hu : x ∈ interior (translate u K)) : allowed (base x-u) := by
      rw [← base_shift]
      apply int_base
      let S := (fun z => z + pt u) ⁻¹' interior (translate u K)
      have op : IsOpen S := isOpen_interior.preimage (continuous_id.add continuous_const)
      refine interior_maximal (t:=S) ?_ op (by simpa [S])
      intro z hz
      have hh : z + pt u ∈ translate u K := interior_subset hz
      simpa [translate] using hh
    have he : res (base x-a) = res (base x-b) := by
      simp only [L,res,Prod.fst_sub,Prod.snd_sub] at ha hb ⊢; omega
    exact ne (sub_right_inj.mp (rep_unique (hx a h₁) (hx b h₂) he))

end Fedorov.Tricube
