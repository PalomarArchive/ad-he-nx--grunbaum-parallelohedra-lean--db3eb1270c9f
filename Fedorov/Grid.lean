module

public import Fedorov.Imports

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Barycentric coordinates for the entire Freudenthal triangulation. -/

noncomputable section
namespace Fedorov
open Set Topology

abbrev V := ℤ × ℤ × ℤ
abbrev P := ℝ × ℝ × ℝ
abbrev Bag := Finset V

def pt (v : V) : P := (v.1, v.2.1, v.2.2)

@[simp] theorem pt_add (u v : V) : pt (u+v) = pt u + pt v := by
  simp [pt]
@[simp] theorem pt_sub (u v : V) : pt (u-v) = pt u - pt v := by
  simp [pt]
@[simp] theorem pt_zero : pt 0 = 0 := by simp [pt]

theorem pt_inj : Function.Injective pt := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩
  simp [pt]

def oscill (x : P) : ℝ :=
  max 0 (max x.1 (max x.2.1 x.2.2)) - min 0 (min x.1 (min x.2.1 x.2.2))

def hat (x : P) (v : V) : ℝ := max 0 (1 - oscill (x - pt v))

theorem hat_nn (x : P) (v : V) : 0 ≤ hat x v := le_max_left _ _

@[fun_prop] theorem continuous_hat (v : V) : Continuous (fun x => hat x v) := by
  unfold hat oscill
  fun_prop

theorem hat_shift (x : P) (c v : V) : hat (pt c+x) (c+v) = hat x v := by
  simp only [hat, pt_add, add_sub_add_left_eq_sub]

abbrev v0 : V := (0,0,0)
abbrev v1 : V := (1,0,0)
abbrev v2 : V := (1,1,0)
abbrev v3 : V := (1,1,1)

theorem standard_hats {x y z : ℝ} (h1 : x ≤ 1) (h2 : y ≤ x) (h3 : z ≤ y) (h4 : 0 ≤ z) (v : V) :
    hat (x,y,z) v =
    if v = v0 then 1-x else if v = v1 then x-y else if v = v2 then y-z else
    if v = v3 then z else 0 := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hy' : y ≤ 1 := by linarith
  have hz' : z ≤ 1 := by linarith
  split_ifs with ha hb hc hd
  · subst v
    norm_num [hat, oscill, v0, pt, max_eq_left h3, max_eq_left h2, max_eq_right hx,
      min_eq_right h3, min_eq_right (h3.trans h2), min_eq_left h4, sub_nonneg.mpr h1]
  · subst v
    have e : x-1 ≤ 0 := by linarith
    have f : x-1 ≤ z := by linarith
    norm_num [hat, oscill, v1, pt, max_eq_left h3, max_eq_right (e.trans hy),
      max_eq_right hy, min_eq_right h3, min_eq_left f, min_eq_right e]
    rw [show 1 - (y - (x - 1)) = x - y by ring, max_eq_right (sub_nonneg.mpr h2)]
  · subst v
    have e : x-1 ≤ 0 := by linarith
    have f : y-1 ≤ x-1 := by linarith
    norm_num [hat, oscill, v2, pt, max_eq_right (e.trans h4),
      max_eq_right ((f.trans e).trans h4), max_eq_right h4, min_eq_left ((f.trans e).trans h4),
      min_eq_right f, min_eq_right (f.trans e)]
    rw [show 1 - (z - (y - 1)) = y - z by ring, max_eq_right (sub_nonneg.mpr h3)]
  · subst v
    have e : x-1 ≤ 0 := by linarith
    have f : y-1 ≤ x-1 := by linarith
    have g : z-1 ≤ y-1 := by linarith
    norm_num [hat, oscill, v3, pt, max_eq_left g, max_eq_left f, max_eq_left e,
      min_eq_right g, min_eq_right (g.trans f), min_eq_right (g.trans (f.trans e))]
    exact h4
  · apply max_eq_left
    rcases v with ⟨a,b,c⟩
    simp only [oscill, pt, Prod.fst_sub, Prod.snd_sub]
    by_contra! h
    let A := x - (a:ℝ)
    let B := y - (b:ℝ)
    let C := z - (c:ℝ)
    let M := max 0 (max A (max B C))
    let m := min 0 (min A (min B C))
    change 0 < 1 - (M - m) at h
    have p : 0 ≤ M := le_max_left ..
    have q : m ≤ 0 := min_le_left ..
    have a1 : A ≤ M := le_trans (le_max_left ..) (le_max_right ..)
    have b1 : B ≤ M := le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
    have c1 : C ≤ M := le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
    have a2 : m ≤ A := le_trans (min_le_right ..) (min_le_left ..)
    have b2 : m ≤ B := le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_left ..))
    have c2 : m ≤ C := le_trans (min_le_right ..) (le_trans (min_le_right ..) (min_le_right ..))
    have d1 : (a:ℝ) < 2 := by dsimp [A] at a2; linarith
    have d2 : (b:ℝ) < a + 1 := by dsimp [A,B] at a1 b2; linarith
    have d3 : (c:ℝ) < b + 1 := by dsimp [B,C] at b1 c2; linarith
    have d4 : (-1:ℝ) < c := by dsimp [C] at c1; linarith
    norm_cast at d1 d2 d3 d4
    simp only [v0, v1, v2, v3, Prod.mk.injEq] at ha hb hc hd
    omega

inductive Order where
  | xyz | xzy | yxz | yzx | zxy | zyx
  deriving DecidableEq, Repr, Fintype

def Order.run {A : Type} (o : Order) (v : A × A × A) : A × A × A :=
  match o with
  | .xyz => v
  | .xzy => (v.1,v.2.2,v.2.1)
  | .yxz => (v.2.1,v.1,v.2.2)
  | .yzx => (v.2.2,v.1,v.2.1)
  | .zxy => (v.2.1,v.2.2,v.1)
  | .zyx => (v.2.2,v.2.1,v.1)

def Order.rev : Order → Order
  | .yzx => .zxy
  | .zxy => .yzx
  | o => o

@[simp] theorem Order.cancel {A : Type} (o : Order) (v : A × A × A) :
    o.run (o.rev.run v) = v := by cases o <;> rfl
@[simp] theorem Order.cancel' {A : Type} (o : Order) (v : A × A × A) :
    o.rev.run (o.run v) = v := by cases o <;> rfl

theorem Order.inj {A : Type} (o : Order) : Function.Injective (@Order.run A o) := by
  intro a b h
  simpa only [Order.cancel'] using congrArg o.rev.run h

@[simp] theorem Order.add {A : Type} [Add A] (o : Order) (x y : A × A × A) :
    o.run (x + y) = o.run x + o.run y := by cases o <;> rfl

theorem hat_perm (o : Order) (x : P) (v : V) : hat (o.run x) (o.run v) = hat x v := by
  cases o <;> simp only [hat, oscill, Order.run, pt, Prod.fst_sub, Prod.snd_sub,
    max_comm, max_left_comm, max_assoc, min_comm, min_left_comm, min_assoc]

structure Cell where
  base : V
  ord : Order
  deriving DecidableEq, Repr

def Cell.vert (c : Cell) (v : V) : V := c.base + c.ord.run v
def Cell.bag (c : Cell) : Bag := {c.vert v0, c.vert v1, c.vert v2, c.vert v3}
def Cell.loc (c : Cell) (x : P) := pt c.base + c.ord.run x

theorem Cell.inj (c : Cell) : Function.Injective c.vert :=
  fun _ _ h => c.ord.inj (add_left_cancel h)

theorem Cell.hats (c : Cell) {x y z : ℝ} (h1 : x ≤ 1) (h2 : y ≤ x) (h3 : z ≤ y) (h4 : 0 ≤ z) (v : V) :
    hat (c.loc (x,y,z)) v =
    if v = c.vert v0 then 1-x else if v = c.vert v1 then x-y else if v = c.vert v2 then y-z else
    if v = c.vert v3 then z else 0 := by
  obtain ⟨u,rfl⟩ : ∃ u, v = c.vert u :=
    ⟨c.ord.rev.run (v - c.base), by simp [Cell.vert]⟩
  simp only [c.inj.eq_iff]
  unfold Cell.loc Cell.vert
  rw [hat_shift, hat_perm, standard_hats h1 h2 h3 h4]

theorem sorted (x : P) : ∃ (o : Order) (a b c : ℝ), x = o.run (a,b,c) ∧ b ≤ a ∧ c ≤ b := by
  rcases x with ⟨a,b,c⟩
  rcases le_total b a with h|h
  · rcases le_total c b with k|k
    · exact ⟨.xyz,a,b,c,rfl,h,k⟩
    rcases le_total c a with l|l
    · exact ⟨.xzy,a,c,b,rfl,l,k⟩
    exact ⟨.zxy,c,a,b,rfl,l,h⟩
  rcases le_total c a with k|k
  · exact ⟨.yxz,b,a,c,rfl,h,k⟩
  rcases le_total c b with l|l
  · exact ⟨.yzx,b,c,a,rfl,l,k⟩
  exact ⟨.zyx,c,b,a,rfl,l,h⟩

theorem grid_cover (x : P) :
    ∃ (t : Cell) (a b c : ℝ), x = t.loc (a,b,c) ∧ a ≤ 1 ∧ b ≤ a ∧ c ≤ b ∧ 0 ≤ c := by
  let v : V := (⌊x.1⌋, ⌊x.2.1⌋, ⌊x.2.2⌋)
  have lo : (0:P) ≤ x - pt v := by
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_nonneg.mpr (Int.floor_le _), sub_nonneg.mpr (Int.floor_le _)⟩
  have hi : x - pt v ≤ (1,1,1) := by
    exact ⟨sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le,
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le,
      sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le⟩
  obtain ⟨o,a,b,c,he,hb,hc⟩ := sorted (x - pt v)
  rw [he] at lo hi
  refine ⟨⟨v,o⟩,a,b,c, (sub_eq_iff_eq_add'.mp he), ?_, hb,hc, ?_⟩
  all_goals
    cases o <;> simp [Order.run, Prod.le_def] at lo hi <;> grind

end Fedorov
