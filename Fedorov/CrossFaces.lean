module

public import Fedorov.KeyCheck
public import Fedorov.Pairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! No direction occurs in two different rows of the fine triangle pairing.
The integer keys prove separation only. They are never used as an approximation
to a plane equality. -/
noncomputable section
namespace Fedorov.Semi
open Set Topology

theorem key_eq {n m : V} (hn : n.1 ≠ 0) (hm : m.1 ≠ 0)
    (e : n.2.1*m.1 = m.2.1*n.1) : key n = key m := by
  have hp : 0 < n.1*n.1 := mul_self_pos.mpr hn
  have hq : 0 < m.1*m.1 := mul_self_pos.mpr hm
  unfold key
  rw [← Int.mul_ediv_mul_of_pos _ _ hq,← Int.mul_ediv_mul_of_pos (m.1*m.2.1*1000000000000000000) _ hp]
  congr 1
  · linear_combination n.1*m.1*1000000000000000000 * e
  · ring

theorem normal_ne (i : Ix) : normal i ≠ 0 := by
  intro e; exact (allOK i).1 (congrArg Prod.fst e)

theorem N_ne (i : Ix) : pt (normal i) ≠ 0 :=
  fun h => normal_ne i (pt_inj (h.trans pt_zero.symm))

theorem parallel {i j : Ix} {a b : ℝ}
    (h : plane (pt (normal i)) a = plane (pt (normal j)) b) : i = j := by
  obtain ⟨r,_,he,_⟩ := plane_proportional (N_ne i) (N_ne j) h.subset
  have ex := he (1,0,0)
  have ey := he (0,1,0)
  simp [lin,pt] at ex ey
  have e : ((normal i).2.1:ℝ)*(normal j).1 = (normal j).2.1*(normal i).1 := by
    rw [ex,ey]; ring
  have k := key_eq (allOK i).1 (allOK j).1 (by exact_mod_cast e)
  apply serial_inj
  rw [← (allOK i).2.2,k,(allOK j).2.2]

def height (i : Ix) := q * dot (normal i) (R (facet (i,false)).a)
def level (i : Tag) :=
  if i.2 then height i.1 + lin (pt (normal i.1)) (pt (step i.1.1)) else height i.1
def H (i : Tag) := plane (pt (normal i.1)) (level i)

theorem flatBase (i : Ix) : Flat (H (i,false)) (F (i,false)) :=
  Triple.flat smallD qpos.ne' encode (reg (i,false)) (normal_ne i)

theorem flat (i : Tag) : Flat (H i) (F i) := by
  rcases i with ⟨i,_|_⟩
  · exact flatBase i
  · rw [shifted]
    exact (flatBase i).slide (N_ne i) (pt (step i.1))

theorem mates_distinct (i : Ix) : H (i,false) ≠ H (i,true) := by
  intro he
  obtain ⟨x,hx⟩ := (flatBase i).ne
  have h₁ := (flatBase i).sub hx
  have h₂ := he.subset h₁
  change lin (pt (normal i)) x = height i at h₁
  change lin (pt (normal i)) x = height i + lin (pt (normal i)) (pt (step i.1)) at h₂
  rw [lin_cast,h₁] at h₂
  have hz : (dot (normal i) (step i.1) : ℝ) = 0 := by linarith
  exact (allOK i).2.1 (by exact_mod_cast hz)

theorem plane_inj : Function.Injective H := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  have hij := parallel (i:=i) (j:=j) e
  subst j
  cases s <;> cases t
  · rfl
  · exact False.elim (mates_distinct i e)
  · exact False.elim (mates_distinct i e.symm)
  · rfl

theorem facet_compact (i) : IsCompact (F i) := (compact_region (reg i)).image E.continuous

theorem atlas : Atlas Finset.univ F H (frontier U) :=
  ⟨by simpa using front,fun i _ => flat i,fun i _ => (facet_compact i).isClosed,
    fun _ _ _ _ e => plane_inj e⟩

theorem count : (Faces (frontier U)).ncard = 2368 := by
  rw [atlas.faces, Set.InjOn.ncard_image atlas.inj, Set.ncard_coe_finset,Finset.card_univ]
  simp [Tag,Ix,TileIx,Row]

theorem disks : DistinctDisks (frontier U) :=
  atlas.disks (fun i _ => Triple.disk E (reg i) (sz i))

theorem single_pairs : Nonempty (Pairing (frontier U) Ix) := by
  apply atlas.pointwise_pairing _ (u:=fun i => pt (step i.1)) (fun i => (shifted i).symm)
  intro i
  exact (warp_convex smallD (reg i)).isConnected (flat i).ne

theorem force_one {J : Type} (p : Pairing (frontier U) J) (i : Ix) :
    ∃ j, p.delta j = pt (step i.1) ∨ -p.delta j = pt (step i.1) := by
  have force {k l : J × Bool} {v : P} (hk : k ≠ l) (hc : p.color (F (i,false)) = k)
      (tr : (fun x => v+x) '' part (frontier U) p.color k = part (frontier U) p.color l) :
      v = pt (step i.1) := by
    obtain ⟨⟨j,b⟩,hne,_,he,hs⟩ := patch_containment atlas hk tr hc (N_ne i)
      (rfl : H (i,false) = plane (pt (normal i)) (height i))
    have hij := parallel (i:=i) (j:=j) he
    subst j
    cases b
    · exact False.elim (hne rfl)
    rw [shifted] at hs
    exact shift_unique (facet_compact _) (flat _).ne hs
  obtain ⟨j,b,hj⟩ : ∃ j b, p.color (F (i,false)) = (j,b) :=
    ⟨_,_,rfl⟩
  refine ⟨j,?_⟩
  cases b
  · exact Or.inl (force (by simp) hj (p.paired j))
  · exact Or.inr (force (by simp) hj (pair_inverse (p.paired j)))

theorem lower_bound {J : Type} [Fintype J] (p : Pairing (frontier U) J) : 20 ≤ Fintype.card J := by
  have lab (v : ↥stepsSet) : ∃ j, p.delta j = pt v ∨ -p.delta j = pt v := by
    obtain ⟨r,_,he⟩ := Finset.mem_image.mp v.property
    rw [← he]
    exact force_one p (r,0,0,false)
  choose g hg using lab
  have inj : Function.Injective g := by
    intro v w h
    have a := hg v
    rw [h] at a
    have b := hg w
    have no : pt v ≠ -(pt w) := by
      intro he
      apply step_sign v v.property w w.property
      apply pt_inj
      rw [he]; simp [pt]
    apply Subtype.ext
    apply pt_inj
    rcases a with a|a <;> rcases b with b|b
    · exact a.symm.trans b
    · exact False.elim (no (by rw [← a,← b,neg_neg]))
    · exact False.elim (no (by rw [← a,← b]))
    · exact a.symm.trans b
  have hc := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe,step_count] at hc

end Fedorov.Semi
