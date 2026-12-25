module

public import Fedorov.Deform

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A common interface for scaled integer triangle certificates. -/
noncomputable section
namespace Fedorov
open Set Topology

structure Triple where
  a : V
  b : V
  c : V
  deriving DecidableEq, Inhabited, Repr

namespace Triple

def bag (t : Triple) : Bag := {t.a,t.b,t.c}
def normal (t : Triple) (R : V → V) : V := cross (R t.b-R t.a) (R t.c-R t.a)
def wall (t : Triple) (R : V → V) (q : ℝ) :=
  plane (pt (t.normal R)) (q * dot (t.normal R) (R t.a))
def image (t : Triple) (E : P ≃ₜ P) := E '' region t.bag

theorem form {D} (h : Small D) {t : Triple} (reg : Regular t.bag) :
    t.image (warp h) = tri (warp h (pt t.a)) (warp h (pt t.b)) (warp h (pt t.c)) :=
  warp_triangle h reg

theorem flat {D} (h : Small D) {R : V → V} {q : ℝ} (hq : q ≠ 0)
    (encode : ∀ v, warp h (pt v) = q • pt (R v))
    {t : Triple} (reg : Regular t.bag) (good : t.normal R ≠ 0) :
    Flat (t.wall R q) (t.image (warp h)) := by
  let a := pt (R t.a)
  let b := pt (R t.b)
  let c := pt (R t.c)
  let n := pt (t.normal R)
  have he : n = cross (b-a) (c-a) := by simp [n,normal,a,b,c]
  have hn : n ≠ 0 := fun h => good (pt_inj (h.trans pt_zero.symm))
  have hcross : cross (q • b - q • a) (q • c - q • a) ≠ 0 := by
    have eq : cross (q • b - q • a) (q • c - q • a) = (q*q) • n := by
      rw [he]; ext <;> simp [cross] <;> ring
    rw [eq]
    exact smul_ne_zero (mul_ne_zero hq hq) hn
  have ea : lin n a = dot (t.normal R) (R t.a) := lin_cast _ _
  have eb : lin n b = lin n a := sub_eq_zero.mp (by rw [← lin_sub,he,lin_cross_left])
  have ec : lin n c = lin n a := sub_eq_zero.mp (by rw [← lin_sub,he,lin_cross_right])
  rw [form h reg,encode,encode,encode]
  have tr := tri_flat hcross
  have hp : IsPlane (t.wall R q) := ⟨_,_,hn,rfl⟩
  have sub : tri (q • a) (q • b) (q • c) ⊆ t.wall R q := by
    unfold wall
    apply tri_in
    · rw [lin_smul, show lin (pt (t.normal R)) a = _ from ea]
    · rw [lin_smul, show lin (pt (t.normal R)) b = _ from eb,ea]
    · rw [lin_smul, show lin (pt (t.normal R)) c = _ from ec,ea]
  rw [← tr.unique hp sub]
  exact tr

theorem disk (E : P ≃ₜ P) {t : Triple} (hr : Regular t.bag) (sz : t.bag.card = 3) :
    IsDisk (t.image E) := by
  obtain ⟨e⟩ := triangle_disk hr sz
  exact ⟨(E.image _).symm.trans e⟩

theorem wall_ne {R : V → V} {q : ℝ} (hq : q ≠ 0)
    {t u : Triple} (diff : ∃ v ∈ t.bag, dot (u.normal R) (R v) ≠ dot (u.normal R) (R u.a))
    {D} (h : Small D) (encode : ∀ v, warp h (pt v) = q • pt (R v))
    (ht : Flat (t.wall R q) (t.image (warp h))) : t.wall R q ≠ u.wall R q := by
  intro he
  obtain ⟨v,hv,hn⟩ := diff
  have hm := ht.sub (show warp h (pt v) ∈ t.image (warp h) from ⟨_,vertex_mem hv,rfl⟩)
  rw [he,encode] at hm
  change lin _ (q • pt (R v)) = q * _ at hm
  rw [lin_smul,lin_cast] at hm
  exact hn (Int.cast_injective (α:=ℝ) (mul_left_cancel₀ hq hm))

end Triple

theorem Atlas.disks {ι : Type} {I : Finset ι} {A H : ι → Set P} {S : Set P}
    (h : Atlas I A H S) (d : ∀ i ∈ I, IsDisk (A i)) : DistinctDisks S := by
  unfold DistinctDisks
  rw [h.faces]
  constructor
  · rintro _ ⟨i,hi,rfl⟩; exact d i hi
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ J j' ai bj
    exact congrArg A (h.distinct i hi j hj (((h.flat i hi).unique j' ai).trans
      ((h.flat j hj).unique j' bj).symm))

theorem image_ball {K : Set P} (b : Ball3 K) (E : P ≃ₜ P) : Ball3 (E '' K) := by
  obtain ⟨g⟩ := b
  exact ⟨(E.image K).symm.trans g⟩

theorem deformed_poly {K : Set P} (ck : IsCompact K) (ik : (interior K).Nonempty)
    (rk : closure (interior K) = K) {ι : Type} [Finite ι] (t : ι → Triple)
    (cov : frontier K = ⋃ i, region (t i).bag) (reg : ∀ i, Regular (t i).bag)
    {D} (h : Small D) : Polyhedral (warp h '' K) := by
  apply triangles_poly (ck.image (warp h).continuous) (by
    rw [← Homeomorph.image_interior]; exact ik.image _)
    (by rw [← Homeomorph.image_interior,← Homeomorph.image_closure,rk])
    (A:=fun i => (t i).image (warp h))
  · rw [← Homeomorph.image_frontier,cov,Set.image_iUnion]; rfl
  · intro i
    exact ⟨_,_,_,Triple.form h (reg i)⟩

theorem missing {D} (h : Small D) {K : Set P} {v : V} (off : ∀ x ∈ K, hat x v = 0)
    {y} (hi : 1/16 < hat y v) : y ∉ warp h '' K := by
  rintro ⟨x,hx,rfl⟩
  have hxy := lipschitzWith_iff_norm_sub_le.mp (lipschitz_hat v) (warp h x) x
  have e : warp h x - x = interpol D x := by change x + interpol D x - x = _; abel
  rw [off x hx,sub_zero,Real.norm_of_nonneg (hat_nn _ _),e] at hxy
  norm_num at hxy
  linarith [interpol_small h x]

end Fedorov
