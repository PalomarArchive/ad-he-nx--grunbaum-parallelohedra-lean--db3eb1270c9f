module

public import Fedorov.Noise
public import Fedorov.Pairs

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov.Semi
open Set Topology

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def coarse (p : V) : V := (p.1/4,p.2.1/4,p.2.2/4)
def slot (p : V) : ℕ := (16*(p.1%4) + 4*(p.2.1%4) + p.2.2%4).toNat
def noise (p : V) : V := ((noiseTable[(res (coarse p)).toNat]?.getD [])[slot p]?).getD 0

def limited (v : V) := |v.1| ≤ 1000000 ∧ |v.2.1| ≤ 1000000 ∧ |v.2.2| ≤ 1000000
instance (v) : Decidable (limited v) := by unfold limited; infer_instance

theorem limits : ∀ r ∈ noiseTable, ∀ v ∈ r, limited v := by decide +kernel

theorem bound (p : V) : limited (noise p) := by
  unfold noise
  cases e : noiseTable[(res (coarse p)).toNat]? with
  | none => simp; decide
  | some r =>
    simp only [Option.getD_some]
    cases f : r[slot p]? with
    | none => exact (by decide : limited 0)
    | some v => exact limits r (List.mem_of_getElem? e) v (List.mem_of_getElem? f)

def scale : ℤ := 1000000000000
def q : ℝ := (scale:ℝ)⁻¹
def D (p : V) : P := q • pt (noise p)
def R (p : V) : V := (scale*p.1,scale*p.2.1,scale*p.2.2) + noise p

theorem qpos : 0 < q := by norm_num [scale,q]

theorem smallD : Small D := by
  intro v
  obtain ⟨a,b,c⟩ := bound v
  have ab : ‖pt (noise v)‖ ≤ 1000000 := by
    simp only [pt,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩
  rw [D,norm_smul,Real.norm_of_nonneg qpos.le]
  exact (mul_le_mul_of_nonneg_left ab qpos.le).trans (by norm_num [q,scale])

abbrev E := warp smallD

theorem periodic : ∀ l, L l → ∀ v, D (l+v) = D v := by
  rintro _ ⟨a,ha,rfl⟩ v
  have hr : res (coarse (four a + v)) = res (coarse v) := by
    simp only [four,coarse,res,Prod.fst_add,Prod.snd_add] at ha ⊢
    omega
  have hs : slot (four a + v) = slot v := by
    unfold slot
    simp only [four,Prod.fst_add,Prod.snd_add]
    omega
  simp only [D,noise,hr,hs]

theorem encode (v) : E (pt v) = q • pt (R v) := by
  rw [warp_pt]
  ext <;> simp [R,D,pt,q,scale] <;> ring

def U := E '' K
def F (i : Tag) := (facet i).image E
def normal (i : Ix) := (facet (i,false)).normal R

theorem shifted (i : Ix) : F (i,true) = (fun x => pt (step i.1) + x) '' F (i,false) := by
  simp only [F,Triple.image,mate_bag]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨E (y-pt (step i.1)),⟨_,region_shift.mp hy,rfl⟩,?_⟩
    dsimp only [E]
    rw [← warp_shift smallD (periodic _ (period i)),add_sub_cancel]
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨pt (step i.1)+y,region_shift.mpr (by simpa),warp_shift smallD (periodic _ (period i)) y⟩

theorem front : frontier U = ⋃ i, F i := by
  rw [U,← Homeomorph.image_frontier,facets,Set.image_iUnion]; rfl

theorem polyhedron : Polyhedral U := deformed_poly compact inner regular facet facets reg smallD

theorem tiling : Tiles L U := warp_tiles smallD periodic tiles

theorem nonconvex : ¬ Convex ℝ U := by
  intro hc
  have mem (v : V) (h : pt v ∈ K) : E (pt v) ∈ U := ⟨_,h,rfl⟩
  have hm := hc (mem (34,2,2) (inK.mpr (by norm_num [pt])))
    (mem (2,34,2) (inK.mpr (by norm_num [pt]))) (a:=1/2) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  refine missing smallD (K:=K) (v:=(18,18,2)) ?_ ?_ hm
  · intro x hx
    have low : min 0 (min (x.1 - 18) (min (x.2.1-18) (x.2.2-2))) ≤ -14 := by
      obtain ⟨_,_,_,_,_,_,xy,_⟩ := inK.mp hx
      simp only [min_le_iff]; rcases xy with h|h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    unfold hat oscill
    apply max_eq_left
    norm_num only [pt,Prod.fst_sub,Prod.snd_sub,Int.cast_ofNat]
    linarith [le_max_left (0:ℝ) (max (x.1-18) (max (x.2.1-18) (x.2.2-2)))]
  · have a : noise (34,2,2) = (279815,-482964,-711476) := by decide +kernel
    have b : noise (2,34,2) = (-764820,837465,504470) := by decide +kernel
    rw [encode,encode]
    norm_num [hat,oscill,R,pt,scale,q,a,b,max_def,min_def]

end Fedorov.Semi
