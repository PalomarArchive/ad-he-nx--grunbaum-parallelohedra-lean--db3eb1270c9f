module

public import Fedorov.Model

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Fedorov
open Set Topology

/-- Only the needed vertices and edges are certified. Additional edges or vertices
in a model could not invalidate a minor. -/
structure Cert where
  vertex : List (V × V)
  edge : List (V × V × V)
  branch : Q → List V

def linked (E : List (V × V × V)) (a b : V) : Prop :=
  ∃ e ∈ E, (a=e.1 ∧ b=e.2.1) ∨ (b=e.1 ∧ a=e.2.1)

instance (E a b) : Decidable (linked E a b) := by unfold linked; infer_instance

def grows (E : List (V × V × V)) : List V → Bool
  | [] => false
  | [_] => true
  | x::y::xs => decide (∃ z ∈ y::xs, linked E x z) && grows E (y::xs)

def Cert.valid (c : Cert) (G : List V) : Prop :=
  (∀ a ∈ c.vertex, Witness G a.1 a.1 a.2) ∧
  (∀ e ∈ c.edge, e.1 ≠ e.2.1 ∧ Witness G e.1 e.2.1 e.2.2) ∧
  (∀ i, c.branch i ≠ [] ∧ grows c.edge (c.branch i) ∧
    ∀ a ∈ c.branch i, ∃ p ∈ c.vertex, p.1 = a) ∧
  (∀ i j, ∀ a ∈ c.branch i, a ∈ c.branch j → i=j) ∧
  ∀ i j, cube i j → ∃ a ∈ c.branch i, ∃ b ∈ c.branch j, linked c.edge a b

instance (c G) : Decidable (Cert.valid c G) := by unfold Cert.valid; infer_instance

def cluster (Z : Set P) (A : List V) := {x | ∃ v ∈ A, x ∈ arm Z (pt v)}

theorem arm_into {v : V} {A : List V} (Z : Set P) (hv : v ∈ A) :
    arm Z (pt v) ⊆ cluster Z A := fun _ h => ⟨v,hv,h⟩

theorem bridge {Z : Set P} {X Y : Set P} (hx : IsPreconnected X) (hy : IsPreconnected Y)
    {a b : P} (ha : arm Z a ⊆ X) (hb : arm Z b ⊆ Y) (e : Rib Z a b) :
    IsPreconnected (X ∪ Y) := by
  have ha' := arm_contains Z a
  have hb' := arm_contains Z b
  have u := hx.union a (ha ha') (Or.inl ha') (arm_union e)
  have v := u.union b (Or.inr (Or.inr hb')) (hb hb') hy
  have eq : X ∪ (arm Z a ∪ arm Z b) ∪ Y = X ∪ Y := by
    exact Subset.antisymm (union_subset (union_subset subset_union_left (union_subset_union ha hb)) subset_union_right) (union_subset_union subset_union_left (Subset.refl _))
  rwa [eq] at v

theorem Cert.valid.point {c : Cert} {G} (h : c.valid G) {i a} (ha : a ∈ c.branch i) :
    Extreme (model G) (pt a) := by
  obtain ⟨p,hp,rfl⟩ := (h.2.2.1 i).2.2 a ha
  exact (h.1 p hp).support

theorem Cert.valid.rib {c : Cert} {G} (h : c.valid G) {a b}
    (ha : Extreme (model G) (pt a)) (hb : Extreme (model G) (pt b))
    (hl : linked c.edge a b) : Rib (model G) (pt a) (pt b) := by
  obtain ⟨e,he,hp⟩ := hl
  obtain ⟨hne,hw⟩ := h.2.1 e he
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fun h => hne (pt_inj h),ha,hb,hw.support⟩
  · exact Rib.symm ⟨fun h => hne (pt_inj h),hb,ha,hw.support⟩

theorem Cert.valid.connected {c : Cert} {G} (h : c.valid G) {A : List V}
    (he : ∀ a ∈ A, Extreme (model G) (pt a)) (g : grows c.edge A) :
    IsPreconnected (cluster (model G) A) := by
  induction A using grows.induct with
  | case1 => simp [grows] at g
  | case2 a =>
    have e : cluster (model G) [a] = arm (model G) (pt a) := by ext; simp [cluster]
    rw [e]; exact arm_connected _ _
  | case3 x y xs ih =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨z,hz,hlink⟩,ht⟩ := g
    have eq : cluster (model G) (x::y::xs) =
        arm (model G) (pt x) ∪ cluster (model G) (y::xs) := by
      ext; simp [cluster,or_and_right,exists_or]
    rw [eq]
    have h₀ := he x (by simp)
    have h₁ := he z (List.mem_cons_of_mem _ hz)
    exact bridge (arm_connected _ _) (ih (fun _ hm => he _ (List.mem_cons_of_mem _ hm)) ht)
      (Subset.refl _) (arm_into _ hz) (h.rib h₀ h₁ hlink)

structure CubeIn (Z : Set P) where
  A : Q → Set P
  sub : ∀ i, A i ⊆ skeleton Z
  point : ∀ i, ∃ a ∈ A i, Extreme Z a
  conn : ∀ i, IsPreconnected (A i)
  join : ∀ i j, cube i j → IsPreconnected (A i ∪ A j)
  sep : ∀ i j, ∀ x ∈ A i, x ∈ A j → i = j

theorem Cert.valid.minor {c : Cert} {G} (h : c.valid G) : Nonempty (CubeIn (model G)) := by
  let A := fun i => cluster (model G) (c.branch i)
  have conn (i) : IsPreconnected (A i) :=
    h.connected (fun _ ha => h.point ha) (h.2.2.1 i).2.1
  refine ⟨A,?_,?_,conn,?_,?_⟩
  · rintro i x ⟨v,hv,hx⟩
    exact arm_sub (h.point hv) hx
  · intro i
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (h.2.2.1 i).1
    exact ⟨pt a,⟨a,ha,arm_contains _ _⟩,h.point ha⟩
  · intro i j ij
    obtain ⟨a,ha,b,hb,hl⟩ := h.2.2.2.2 i j ij
    exact bridge (conn i) (conn j) (arm_into _ ha) (arm_into _ hb)
      (h.rib (h.point ha) (h.point hb) hl)
  · rintro i j x ⟨a,ha,xa⟩ ⟨b,hb,xb⟩
    have eq := pt_inj (arm_disjoint (h.point ha) (h.point hb) xa xb)
    exact h.2.2.2.1 i j a ha (eq.symm ▸ hb)

theorem no_embedding {B : List Bag} (narrow : Narrow B) {Z : Set P}
    (minor : Nonempty (CubeIn Z)) {f : P → P} (cont : ContinuousOn f (skeleton Z))
    (inj : InjOn f (skeleton Z)) (maps : MapsTo f (skeleton Z) (net B))
    (corners : ∀ a, Extreme Z a → ∃ v, f a = pt v) : False := by
  obtain ⟨m⟩ := minor
  apply no_cube narrow (fun i => f '' m.A i)
  · rintro i _ ⟨x,hx,rfl⟩
    exact maps (m.sub i hx)
  · intro i
    obtain ⟨a,ha,ea⟩ := m.point i
    obtain ⟨v,hv⟩ := corners a ea
    exact ⟨v,a,ha,hv⟩
  · exact fun i => (m.conn i).image f (cont.mono (m.sub i))
  · intro i j hij
    rw [← image_union]
    exact (m.join i j hij).image f (cont.mono (union_subset (m.sub i) (m.sub j)))
  · rintro i j _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have eq := inj (m.sub j hy) (m.sub i hx) he
    exact m.sep i j x hx (eq ▸ hy)

end Fedorov
