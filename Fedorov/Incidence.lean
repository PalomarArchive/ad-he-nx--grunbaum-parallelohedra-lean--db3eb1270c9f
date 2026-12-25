module

public import Fedorov.Support

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Incidence bounds for all points of a model skeleton. -/
noncomputable section
namespace Fedorov
open Set Topology

def Junction (S : Set P) (x : P) :=
  ∃ A ∈ Faces S, ∃ B ∈ Faces S, ∃ C ∈ Faces S,
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C

def Seam (S : Set P) (x : P) :=
  ∃ A ∈ Faces S, ∃ B ∈ Faces S, A ≠ B ∧ x ∈ A ∧ x ∈ B

structure Incidence (Z : Set P) : Prop where
  vertex : ∀ a, Extreme Z a → Junction (frontier Z) a
  edge : ∀ a b, Rib Z a b →
    ∃ A ∈ Faces (frontier Z), ∃ B ∈ Faces (frontier Z),
      A ≠ B ∧ segment ℝ a b ⊆ A ∧ segment ℝ a b ⊆ B

theorem Incidence.seam {Z} (h : Incidence Z) {x} (hx : x ∈ skeleton Z) :
    Seam (frontier Z) x := by
  rcases hx with hx|⟨a,b,e,hx⟩
  · obtain ⟨A,hA,B,hB,C,_,ab,_,_,ha,hb,_⟩ := h.vertex x hx
    exact ⟨A,hA,B,hB,ab,ha,hb⟩
  obtain ⟨A,hA,B,hB,ab,ha,hb⟩ := h.edge a b e
  exact ⟨A,hA,B,hB,ab,ha hx,hb hx⟩

theorem Incidence.sub {Z} (h : Incidence Z) : skeleton Z ⊆ frontier Z := by
  intro x hx
  obtain ⟨A,hA,_,_,_,ha,_⟩ := h.seam hx
  exact hA.1 ha

def Hits (F : List Cap) (a : V) := F.filter fun p => decide (p.on a)
def Both (F : List Cap) (a b : V) := F.filter fun p => decide (p.on a ∧ p.on b)

def Classified (G : List V) (W : List V) := ∀ a ∈ sums G,
  a ∈ W ∨ ∃ c ∈ sums G, a+a-c ∈ sums G ∧ c ≠ a

def CheckedPair (G : List V) (F : List Cap) (a b : V) :=
  a = b ∨ 2 ≤ (Both F a b).length ∨
    ∃ c ∈ sums G, a+b-c ∈ sums G ∧ cross (b-a) (c-a) ≠ 0

instance (G W) : Decidable (Classified G W) := by unfold Classified; infer_instance
instance (G F a b) : Decidable (CheckedPair G F a b) := by unfold CheckedPair; infer_instance

/-- The extra point in each row is just a hint for the alternative midpoint.
The length bound guarantees every candidate endpoint is checked. -/
def RowTest (G : List V) (F : List Cap) (W : List V) (a : V) (R : List V) : Prop :=
  W.length ≤ R.length ∧ ∀ p ∈ W.zip R, a = p.1 ∨
    (p.2 ≠ a ∧ p.2 ∈ sums G ∧ a+p.1-p.2 ∈ sums G ∧ cross (p.1-a) (p.2-a) ≠ 0) ∨
    2 ≤ (Both F a p.1).length

instance (G F W a R) : Decidable (RowTest G F W a R) := by unfold RowTest; infer_instance

theorem RowTest.sound {G F W a R} (h : RowTest G F W a R) :
    ∀ b ∈ W, CheckedPair G F a b := by
  intro b hb
  have hm : b ∈ (W.zip R).map Prod.fst := by rwa [List.map_fst_zip h.1]
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  rcases h.2 p hp with eq|⟨_,hc,hd,hn⟩|hs
  · exact Or.inl eq
  · exact Or.inr (Or.inr ⟨_,hc,hd,hn⟩)
  · exact Or.inr (Or.inl hs)

structure IncidenceCheck (G W : List V) (F : List Cap) : Prop where
  good : ∀ p ∈ F, Cap.valid G p
  nd : F.Nodup
  diff : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p.diff q
  sum : Classified G W
  corners : ∀ a ∈ W, 3 ≤ (Hits F a).length
  segments : ∀ a ∈ W, ∀ b ∈ W, CheckedPair G F a b

private theorem three {α : Type} {L : List α} (nd : L.Nodup) (h : 3 ≤ L.length) :
    ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  match L with
  | [] | [_] | [_,_] => simp at h
  | a::b::c::R =>
    simp at nd
    exact ⟨a,by simp,b,by simp,c,by simp,nd.1.1,nd.1.2.1,nd.2.1.1⟩

private theorem two {α : Type} {L : List α} (nd : L.Nodup) (h : 2 ≤ L.length) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
  match L with
  | [] | [_] => simp at h
  | a::b::R =>
    simp at nd
    exact ⟨a,by simp,b,by simp,nd.1.1⟩

theorem IncidenceCheck.sound {G W F} (h : IncidenceCheck G W F) : Incidence (model G) := by
  have classify {x} (hx : Extreme (model G) x) :
      ∃ a ∈ W, a ∈ sums G ∧ x = pt a := by
    obtain ⟨a,ha,rfl⟩ := extreme_sum hx
    rcases h.sum a ha with hm|⟨c,hc,hd,ca⟩
    · exact ⟨a,hm,ha,rfl⟩
    have e := alternative_midpoint hx hc hd
    rw [segment_same] at e
    exact False.elim (ca (pt_inj e))
  have ne {p q} (hp : p ∈ F) (hq : q ∈ F) (e : p ≠ q) :
      p.face G ≠ q.face G := (h.diff p hp q hq e).ne (h.good p hp)
  constructor
  · intro x hx
    obtain ⟨a,hm,ha,rfl⟩ := classify hx
    obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := three (h.nd.filter _) (h.corners a hm)
    simp only [List.mem_filter,decide_eq_true_eq] at hp hq hr
    exact ⟨_,(h.good p hp.1).mem,_,(h.good q hq.1).mem,_,(h.good r hr.1).mem,
      ne hp.1 hq.1 pq,ne hp.1 hr.1 pr,ne hq.1 hr.1 qr,Cap.at_face ha hp.2,
      Cap.at_face ha hq.2,Cap.at_face ha hr.2⟩
  · intro x y he
    obtain ⟨a,hm,ha,rfl⟩ := classify he.first
    obtain ⟨b,hn,hb,rfl⟩ := classify he.last
    rcases h.segments a hm b hn with eq|hc|⟨c,hc,hd,ne'⟩
    · exact False.elim (he.ne (congrArg pt eq))
    · obtain ⟨p,hp,q,hq,pq⟩ := two (h.nd.filter _) hc
      simp only [List.mem_filter,decide_eq_true_eq] at hp hq
      exact ⟨_,(h.good p hp.1).mem,_,(h.good q hq.1).mem,ne hp.1 hq.1 pq,
        Cap.along ha hb hp.2.1 hp.2.2,Cap.along ha hb hq.2.1 hq.2.2⟩
    exact False.elim (ne' (segment_collinear (alternative_midpoint he.supp hc hd)))

end Fedorov
