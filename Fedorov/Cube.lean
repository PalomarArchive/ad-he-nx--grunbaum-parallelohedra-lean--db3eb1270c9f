module

public import Fedorov.Imports

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A five-vertex cut proves the cube obstruction without an external pathwidth theorem. -/
namespace Fedorov
open Set

abbrev Q := Fin 8
def cube (a b : Q) : Prop := (a.val ^^^ b.val) ∈ ([1,2,4] : List ℕ)
instance (a b : Q) : Decidable (cube a b) := by unfold cube; infer_instance

def border (s : Finset Q) :=
  s.filter (fun a => ∃ b : Q, b ∉ s ∧ cube a b)

set_option maxHeartbeats 3000000 in
theorem five_cut : ∀ s : Finset Q, s.card = 5 → 4 ≤ (border s).card := by decide +kernel

/-- An interval model of the cube forces a common bag of size at least five.
At the first time six intervals have begun, choose five earliest starters.
At least four of them must still be present, as must a sixth starter. -/
theorem crowd (I : Q → Set ℕ) (nz : ∀ a, (I a).Nonempty)
    (conv : ∀ a, OrdConnected (I a))
    (cross : ∀ a b, cube a b → (I a ∩ I b).Nonempty) :
    ∃ i : ℕ, ∃ A : Finset Q, 5 ≤ A.card ∧ ∀ a ∈ A, i ∈ I a := by
  classical
  let start := fun a => Nat.find (nz a)
  have first (a : Q) : start a ∈ I a := Nat.find_spec (nz a)
  have earlier (a : Q) {i} (hi : i ∈ I a) : start a ≤ i := Nat.find_min' (nz a) hi
  let seen := fun i => Finset.univ.filter (fun a => start a ≤ i)
  have spec (a : Q) (i : ℕ) : a ∈ seen i ↔ start a ≤ i := by simp [seen]
  have en : ∃ i, 6 ≤ (seen i).card := by
    refine ⟨Finset.univ.sup start,?_⟩
    have e : seen (Finset.univ.sup start) = Finset.univ :=
      Finset.eq_univ_of_forall (fun a => (spec _ _).mpr (Finset.le_sup (Finset.mem_univ _)))
    rw [e]; decide
  let i := Nat.find en
  have six : 6 ≤ (seen i).card := Nat.find_spec en
  let S := Finset.univ.filter (fun a => start a < i)
  have sub : S ⊆ seen i := by
    intro a ha
    exact (spec a i).mpr (Finset.mem_filter.mp ha).2.le
  have hs : S.card ≤ 5 := by
    by_cases hz : i = 0
    · simp [S,hz]
    have hlt : i-1 < Nat.find en := by change i-1 < i; omega
    have bound : ¬ 6 ≤ (seen (i-1)).card := Nat.find_min en hlt
    have eq : S = seen (i-1) := by
      ext a; simp [S,seen]; omega
    rw [eq]; omega
  obtain ⟨s,hs₁,hs₂,card⟩ := Finset.exists_subsuperset_card_eq sub hs (by omega : 5 ≤ (seen i).card)
  have nsub : ¬ seen i ⊆ s := fun h => by have := Finset.card_le_card h; omega
  obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp nsub
  have later (b : Q) (hb : b ∉ s) : i ≤ start b :=
    le_of_not_gt (fun e => hb (hs₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)))
  have out : a ∉ border s := fun h => ha' (Finset.mem_filter.mp h).1
  refine ⟨i,insert a (border s),?_,?_⟩
  · rw [Finset.card_insert_of_notMem out]
    have := five_cut s card
    omega
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (le_antisymm (later _ ha') ((spec _ _).mp ha)).symm ▸ first _
    obtain ⟨hb₁,c,hc,hbc⟩ := Finset.mem_filter.mp hb
    obtain ⟨t,tb,tc⟩ := cross b c hbc
    exact (conv b).out (first b) tb ⟨(spec _ _).mp (hs₂ hb₁),(later c hc).trans (earlier _ tc)⟩

/-- A finite path decomposition of width at most w, specified by the interval
of bags in which each vertex occurs. The last condition bounds each bag. -/
def PathwidthLE {α : Type} (adj : α → α → Prop) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (I : α → Set ℕ), (∀ a, (I a).Nonempty) ∧
    (∀ a, I a ⊆ Iio n) ∧ (∀ a, OrdConnected (I a)) ∧
    (∀ a b, adj a b → (I a ∩ I b).Nonempty) ∧
    ∀ t : ℕ, ∀ s : Finset α, (∀ a ∈ s, t ∈ I a) → s.card ≤ w + 1

private def schedule (a : Q) : ℕ × ℕ :=
  ([(0,3),(1,5),(2,6),(4,7),(3,6),(5,7),(6,7),(7,7)] : List (ℕ × ℕ))[a.val]?.getD (0,0)

private def present (a : Q) (t : ℕ) := (schedule a).1 ≤ t ∧ t ≤ (schedule a).2

private instance (a t) : Decidable (present a t) := by unfold present; infer_instance

/-- Both bounds, including an explicit eight-bag decomposition. -/
theorem cube_pathwidth : PathwidthLE cube 4 ∧ ¬ PathwidthLE cube 3 := by
  constructor
  · have bounds : ∀ a, (schedule a).1 ≤ (schedule a).2 ∧ (schedule a).2 < 8 := by decide +kernel
    have meet : ∀ a b, cube a b → ∃ t : Fin 8, present a t ∧ present b t := by decide +kernel
    have cap : ∀ t : Fin 8, (Finset.univ.filter (fun a => present a t)).card ≤ 5 := by decide +kernel
    refine ⟨8,fun a => Icc (schedule a).1 (schedule a).2,
      fun a => nonempty_Icc.mpr (bounds a).1,fun a _ h => lt_of_le_of_lt h.2 (bounds a).2,
      fun _ => ordConnected_Icc,?_,?_⟩
    · intro a b hab
      obtain ⟨t,ht⟩ := meet a b hab
      exact ⟨t,ht⟩
    · intro t s hs
      rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
      · simp
      have ht : t < 8 := lt_of_le_of_lt (hs a ha).2 (bounds a).2
      exact le_trans (Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs i hi⟩)) (cap ⟨t,ht⟩)
  · rintro ⟨_,I,nz,_,conv,edges,cap⟩
    obtain ⟨t,s,hs,h⟩ := crowd I nz conv edges
    have := cap t s h
    omega

end Fedorov
