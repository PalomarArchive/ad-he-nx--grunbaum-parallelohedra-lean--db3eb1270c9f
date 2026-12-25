module

public import Fedorov.CrossFaces

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Sharpness of the lower bound in Proposition 2. Group all the source squares
with the same translation, then translate their union to obtain the other side. -/
noncomputable section
namespace Fedorov.Semi
open Set Topology Relation

private theorem panel_connected (p : Panel) : IsConnected p.area := by
  let f : ℝ × ℝ → P := fun u => pt p.p + p.o.run (u.1,u.2,0)
  have hc : Continuous f := by
    unfold f
    cases p.o <;> simp only [Order.run] <;> fun_prop
  have eq : p.area = f '' (Icc 0 (p.w : ℝ) ×ˢ Icc 0 (p.h : ℝ)) := by
    ext x
    rw [Panel.area_iff]
    constructor
    · rintro ⟨a,b,ha,ha',hb,hb',rfl⟩
      exact ⟨(a,b),⟨⟨ha,ha'⟩,hb,hb'⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨⟨ha,ha'⟩,hb,hb'⟩,rfl⟩
      exact ⟨a,b,ha,ha',hb,hb',rfl⟩
  rw [eq]
  exact ((isConnected_Icc (Nat.cast_nonneg p.w)).prod
    (isConnected_Icc (Nat.cast_nonneg p.h))).image f hc.continuousOn

/-- Test membership of an integer grid point in a square before deformation. -/
private def covers (p : Panel) (a : V) : Prop :=
  let d := p.o.rev.run (a - p.p)
  0 ≤ d.1 ∧ d.1 ≤ p.w ∧ 0 ≤ d.2.1 ∧ d.2.1 ≤ p.h ∧ d.2.2 = 0

private instance (p : Panel) (a : V) : Decidable (covers p a) := by
  unfold covers
  dsimp only
  infer_instance

private theorem covers_mem {p : Panel} {a : V} (h : covers p a) : pt a ∈ p.area := by
  simp only [Panel.area,mem_setOf_eq,← pt_sub,← pt_run]
  simp only [pt]
  simp only [covers] at h
  exact_mod_cast h

/- After the first row for a translation, each source square has its lower
corner on an earlier source square with that same translation. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem previous : ∀ i j : Row, j < i → step j = step i →
    ∃ k : Row, k < i ∧ step k = step i ∧ covers (src k) (src i).p := by
  decide +kernel

private theorem link_rows {v : V} (i j : Row) (hi : step i = v) (hj : step j = v) :
    ReflTransGen (fun r s => ((src r).area ∩ (src s).area).Nonempty ∧ step r = v) i j := by
  have base (r : Row) : pt (src r).p ∈ (src r).area := by
    apply covers_mem
    simp only [covers,sub_self]
    cases (src r).o <;> simp [Order.rev,Order.run]
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨k,hk,eq,hc⟩ := previous j i h (hi.trans hj.symm)
    exact .tail (link_rows i k hi (eq.trans hj))
      ⟨⟨_,covers_mem hc,base j⟩,eq.trans hj⟩
  · subst j
    exact .refl
  · obtain ⟨k,hk,eq,hc⟩ := previous i j h (hj.trans hi.symm)
    exact .head ⟨⟨_,base i,covers_mem hc⟩,hi⟩ (link_rows k j (eq.trans hi) hj)
termination_by i.val + j.val
decreasing_by
  all_goals
    simp only [Fin.lt_def] at *
    omega

private def source (v : ↥stepsSet) : Set P :=
  ⋃ i ∈ {r : Row | step r = v.val}, (src i).area

private theorem source_connected (v : ↥stepsSet) : IsConnected (source v) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
  exact IsConnected.biUnion_of_reflTransGen
    (t:={r : Row | step r = v.val}) (s:=fun i => (src i).area)
    ⟨i,hi⟩ (fun r _ => panel_connected _) (fun r a s b => link_rows r s a b)

/-- Recover a patch from its face indices without enumerating its points. -/
private theorem patch_indices {ι J : Type} [Fintype ι] [Nonempty ι]
    {A H : ι → Set P} {S : Set P} (a : Atlas Finset.univ A H S)
    (c : ι → J × Bool) (k : J × Bool) (x : P) :
    x ∈ part S (c ∘ Function.invFun A) k ↔ ∃ i, c i = k ∧ x ∈ A i := by
  have inj : Function.Injective A := fun _ _ he =>
    a.inj (Finset.mem_univ _) (Finset.mem_univ _) he
  have eq (i : ι) : (c ∘ Function.invFun A) (A i) = c i :=
    congrArg c (Function.leftInverse_invFun inj i)
  constructor
  · rintro ⟨B,hB,hc,hx⟩
    rw [a.faces] at hB
    obtain ⟨i,_,rfl⟩ := hB
    exact ⟨i,(eq i).symm.trans hc,hx⟩
  · rintro ⟨i,hi,hx⟩
    refine ⟨A i,?_,(eq i).trans hi,hx⟩
    rw [a.faces]
    exact ⟨i,Finset.mem_univ _,rfl⟩

/-- The colour of a face records its translation and which side it belongs to. -/
private def classOf (i : Tag) : ↥stepsSet × Bool :=
  (⟨step i.1.1, Finset.mem_image_of_mem step (Finset.mem_univ _)⟩,i.2)

private def colour := classOf ∘ Function.invFun F

private theorem in_patch {v : ↥stepsSet} {b : Bool} {x : P} :
    x ∈ part (frontier U) colour (v,b) ↔
      ∃ r : Row, step r = v.val ∧ ∃ t : TileIx, x ∈ F ((r,t),b) := by
  unfold colour
  rw [patch_indices atlas]
  constructor
  · rintro ⟨⟨⟨r,t⟩,c⟩,hc,hx⟩
    simp only [classOf,Prod.mk.injEq,Subtype.ext_iff] at hc
    exact ⟨r,hc.1,t,by rw [← hc.2]; exact hx⟩
  · rintro ⟨r,hr,t,hx⟩
    exact ⟨((r,t),b),Prod.ext (Subtype.ext hr) rfl,hx⟩

private theorem source_image (v : ↥stepsSet) :
    part (frontier U) colour (v,false) = E '' source v := by
  ext x
  rw [in_patch]
  constructor
  · rintro ⟨r,hr,t,y,hy,rfl⟩
    refine ⟨y,mem_iUnion₂.mpr ⟨r,hr,?_⟩,rfl⟩
    exact (fine_area (sizes r false).1 (sizes r false).2).mpr ⟨t,hy⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,hr,h⟩ := mem_iUnion₂.mp hy
    obtain ⟨t,ht⟩ := (fine_area (sizes r false).1 (sizes r false).2).mp h
    exact ⟨r,hr,t,y,ht,rfl⟩

private theorem paired_patches (v : ↥stepsSet) :
    (fun x => pt v.val + x) '' part (frontier U) colour (v,false) =
      part (frontier U) colour (v,true) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,hr,t,ht⟩ := in_patch.mp hy
    apply in_patch.mpr
    refine ⟨r,hr,t,?_⟩
    rw [shifted,← hr]
    exact ⟨y,ht,rfl⟩
  · intro hx
    obtain ⟨r,hr,t,ht⟩ := in_patch.mp hx
    rw [shifted] at ht
    obtain ⟨y,hy,rfl⟩ := ht
    exact ⟨y,in_patch.mpr ⟨r,hr,t,hy⟩,by rw [← hr]⟩

/-- All faces with the same oriented translation form a single connected
patch on each side. Thus the twenty translation classes suffice. -/
theorem twenty_pairs : Fintype.card ↥stepsSet = 20 ∧
    Nonempty (Pairing (frontier U) ↥stepsSet) := by
  refine ⟨by rw [Fintype.card_coe,step_count],⟨colour,fun v => pt v.val,?_,paired_patches⟩⟩
  rintro ⟨v,b⟩
  have hc : IsConnected (part (frontier U) colour (v,false)) := by
    rw [source_image]
    exact (source_connected v).image E E.continuous.continuousOn
  cases b
  · exact hc
  · rw [← paired_patches]
    exact hc.image _ (continuous_const.add continuous_id).continuousOn

end Fedorov.Semi
