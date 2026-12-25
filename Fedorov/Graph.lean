module

public import Fedorov.Five

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Combinatorial version of the obstruction. The graph of any of the five
types, up to arbitrary graph isomorphism, has a cube minor. Connectedness
is expressed by the elementary cut criterion inside each branch set. -/
noncomputable section
namespace Fedorov
open Set

abbrev Vertices (Z : Set P) := {a // Extreme Z a}
def Adjacent (Z : Set P) (a b : Vertices Z) := Rib Z a.val b.val

def FedorovGraph {α : Type} (adj : α → α → Prop) : Prop :=
  ∃ (k : Kind) (f : Vertices (poly k) ≃ α), ∀ a b, Adjacent (poly k) a b ↔ adj (f a) (f b)

theorem model_graph (k) : FedorovGraph (Adjacent (poly k)) :=
  ⟨k,Equiv.refl _,fun _ _ => Iff.rfl⟩

structure CubeMinor {α : Type} (adj : α → α → Prop) where
  branch : Q → Set α
  ne : ∀ i, (branch i).Nonempty
  disjoint : ∀ i j, ∀ a ∈ branch i, a ∈ branch j → i = j
  connected : ∀ i, ∀ R : α → Prop,
    (∀ a ∈ branch i, ∀ b ∈ branch i, adj a b → (R a ↔ R b)) →
    ∀ a ∈ branch i, ∀ b ∈ branch i, R a ↔ R b
  join : ∀ i j, cube i j → ∃ a ∈ branch i, ∃ b ∈ branch j, adj a b

private theorem propagate {E : List (V × V × V)} {A : List V} (g : grows E A)
    (R : V → Prop) (h : ∀ a ∈ A, ∀ b ∈ A, linked E a b → (R a ↔ R b)) :
    ∀ a ∈ A, ∀ b ∈ A, R a ↔ R b := by
  induction A using grows.induct with
  | case1 => simp
  | case2 a => simp
  | case3 x y xs ih =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨z,hz,hl⟩,ht⟩ := g
    have q := ih ht (fun _ ha _ hb => h _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))
    have step : ∀ a ∈ x::y::xs, R a ↔ R z := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h _ (by simp) _ (List.mem_cons_of_mem _ hz) hl
      exact q _ ha _ hz
    exact fun _ ha _ hb => (step _ ha).trans (step _ hb).symm

/-- Lemma 2 in the form needed here. The five combinatorial types are given
by their generator lists, so a classification theorem is unnecessary. -/
theorem lemma2 {α : Type} {adj : α → α → Prop} (h : FedorovGraph adj) :
    Nonempty (CubeMinor adj) := by
  obtain ⟨k,f,hf⟩ := h
  obtain ⟨c,hc⟩ := model_certificates k
  let B := fun i => {x : α | ∃ v ∈ c.branch i, (f.symm x).val = pt v}
  have node (i) (v) (hv : v ∈ c.branch i) : f ⟨pt v,hc.point hv⟩ ∈ B i :=
    ⟨v,hv,by simp⟩
  have edge {i j a b} (ha : a ∈ c.branch i) (hb : b ∈ c.branch j)
      (hl : linked c.edge a b) : adj (f ⟨pt a,hc.point ha⟩) (f ⟨pt b,hc.point hb⟩) :=
    (hf _ _).mp (hc.rib (hc.point ha) (hc.point hb) hl)
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (hc.2.2.1 i).1
    exact ⟨_,node i v hv⟩
  · rintro i j x ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    exact hc.2.2.2.1 i j v hv (pt_inj (ew.symm.trans ev) ▸ hw)
  · intro i R he
    let T := fun v : V => ∃ a : Vertices (poly k), a.val = pt v ∧ R (f a)
    have rep (x : α) (v : V) (eq : (f.symm x).val = pt v) : T v ↔ R x := by
      constructor
      · rintro ⟨a,ha,hr⟩
        rwa [show a = f.symm x from Subtype.ext (ha.trans eq.symm),f.apply_symm_apply] at hr
      exact fun hr => ⟨f.symm x,eq,by simpa⟩
    have step : ∀ a ∈ c.branch i, ∀ b ∈ c.branch i, linked c.edge a b → (T a ↔ T b) := by
      intro a ha b hb hl
      rw [rep (f ⟨pt a,hc.point ha⟩) a (by simp),rep (f ⟨pt b,hc.point hb⟩) b (by simp)]
      exact he _ (node i a ha) _ (node i b hb) (edge ha hb hl)
    rintro x ⟨v,hv,ev⟩ y ⟨w,hw,ew⟩
    exact (rep x v ev).symm.trans ((propagate (hc.2.2.1 i).2.1 T step v hv w hw).trans (rep y w ew))
  · intro i j ij
    obtain ⟨a,ha,b,hb,hl⟩ := hc.2.2.2.2 i j ij
    exact ⟨_,node _ _ ha,_,node _ _ hb,edge ha hb hl⟩

/-- Contraction of the connected branch sets preserves the pathwidth bound.
An interval in the quotient is the union of the intervals in its branch. -/
theorem CubeMinor.not_width_three {α : Type} {adj : α → α → Prop} (m : CubeMinor adj) :
    ¬ PathwidthLE adj 3 := by
  classical
  rintro ⟨n,I,nz,bnd,conv,meet,size⟩
  apply cube_pathwidth.2
  let J := fun i => {t | ∃ v ∈ m.branch i, t ∈ I v}
  refine ⟨n,J,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := m.ne i
    obtain ⟨t,ht⟩ := nz a
    exact ⟨t,a,ha,ht⟩
  · rintro i t ⟨v,_,ht⟩; exact bnd _ ht
  · intro i
    constructor
    rintro l ⟨a,ha,hl⟩ r ⟨b,hb,hr⟩ t ⟨lt,tr⟩
    by_contra gap
    let R := fun v => ∃ s ∈ I v, s ≤ t
    have left {v u} (hv : v ∈ m.branch i) (hu : u ∈ I v) (q : R v) : u ≤ t := by
      obtain ⟨s,hs,st⟩ := q
      by_contra! h
      exact gap ⟨v,hv,(conv v).out hs hu ⟨st,h.le⟩⟩
    have step : ∀ x ∈ m.branch i, ∀ y ∈ m.branch i, adj x y → (R x ↔ R y) := by
      intro x hx y hy xy
      obtain ⟨u,ux,uy⟩ := meet x y xy
      exact ⟨fun h => ⟨u,uy,left hx ux h⟩,fun h => ⟨u,ux,left hy uy h⟩⟩
    have rb := (m.connected i R step a ha b hb).mp ⟨l,hl,lt⟩
    exact gap ⟨b,hb,le_antisymm (left hb hr rb) tr ▸ hr⟩
  · intro i j ij
    obtain ⟨a,ha,b,hb,ab⟩ := m.join i j ij
    obtain ⟨t,ta,tb⟩ := meet a b ab
    exact ⟨t,⟨a,ha,ta⟩,b,hb,tb⟩
  · intro t s hs
    have hm : ∀ i ∈ s, ∃ v ∈ m.branch i, t ∈ I v := hs
    obtain ⟨z,_⟩ := m.ne 0
    letI : Nonempty α := ⟨z⟩
    choose! f hf ht using hm
    have hi : InjOn f (s : Set Q) := by
      intro i ha j hb e
      exact m.disjoint i j _ (hf i ha) (e.symm ▸ hf j hb)
    rw [← Finset.card_image_of_injOn hi]
    apply size
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact ht i hi

end Fedorov
