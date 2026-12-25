module

public import Fedorov.Theorem1

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Half-space description of the prism model and its eight actual facets. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

private theorem add_segment {G x} (hx : x ∈ model G) (v : V) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t • pt v + x ∈ model (v::G) := by
  have cv : Convex ℝ (model (v::G)) := convex_convexHull _ _
  have sub : model G ⊆ model (v::G) := by
    apply convexHull_min _ cv
    rintro _ ⟨w,hw,rfl⟩
    exact sum_in_model (List.mem_append_left _ hw)
  have tr : model G ⊆ {y | pt v + y ∈ model (v::G)} := by
    apply convexHull_min
    · rintro _ ⟨w,hw,rfl⟩
      change pt v + pt w ∈ model (v::G)
      rw [← pt_add]
      exact sum_in_model (List.mem_append_right _ (List.mem_map_of_mem hw))
    · intro a ha b hb r s hr hs he
      change pt v + (r • a + s • b) ∈ model (v::G)
      rw [show pt v + (r • a + s • b) = r • (pt v + a) + s • (pt v + b) by
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]]
      exact cv ha hb hr hs he
  have h := cv (show pt v + x ∈ model (v::G) from tr hx) (sub hx) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  rwa [smul_add,add_assoc,← add_smul,show t+(1-t)=1 by ring,one_smul] at h

def solidPrism := {p : P | p.1 ∈ Icc (0:ℝ) 2 ∧ p.2.1 ∈ Icc (0:ℝ) 2 ∧
  p.2.2 ∈ Icc (0:ℝ) 1 ∧ p.1-p.2.1 ∈ Icc (-1:ℝ) 1}

theorem prism_convex : Convex ℝ solidPrism := by
  rintro p ⟨px,py,pz,pd⟩ q ⟨qx,qy,qz,qd⟩ r s hr hs he
  refine ⟨convex_Icc _ _ px qx hr hs he, convex_Icc _ _ py qy hr hs he,
    convex_Icc _ _ pz qz hr hs he,?_⟩
  have h := convex_Icc (𝕜:=ℝ) _ _ pd qd hr hs he
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  rwa [smul_sub,smul_sub,sub_add_sub_comm] at h

theorem prism_eq : poly .prism = solidPrism := by
  apply Subset.antisymm
  · apply convexHull_min _ prism_convex
    rintro _ ⟨w,hw,rfl⟩
    have check : ∀ a ∈ sums (directions .prism),
        0 ≤ a.1 ∧ a.1 ≤ 2 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 2 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1 ∧
        -1 ≤ a.1-a.2.1 ∧ a.1-a.2.1 ≤ 1 := by decide +kernel
    obtain ⟨a,b,c,d,e,f,g,h⟩ := check w hw
    simp only [solidPrism,mem_setOf_eq,pt,mem_Icc]
    exact_mod_cast And.intro (And.intro a b) (And.intro (And.intro c d)
      (And.intro (And.intro e f) (And.intro g h)))
  · rintro ⟨x,y,z⟩ ⟨hx,hy,hz,hxy⟩
    let r := max 0 (max (x-1) (y-1))
    have bounds : r ∈ Icc (0:ℝ) 1 ∧ x-r ∈ Icc (0:ℝ) 1 ∧ y-r ∈ Icc (0:ℝ) 1 := by
      simp only [mem_Icc,r,max_def] at *
      split_ifs <;> grind -ring
    have h₀ : pt 0 ∈ model [] := sum_in_model (by simp [sums])
    have h := add_segment (add_segment (add_segment (add_segment h₀ (0,0,1) hz)
      (1,1,0) bounds.1) (0,1,0) bounds.2.2) (1,0,0) bounds.2.1
    convert h using 1
    all_goals first | rfl | (ext <;> simp [pt] <;> ring)

abbrev Side := Fin 8

def cap (i : Side) : Cap :=
  match i.val with
  | 0 => ⟨(-1,0,0),0,(0,0,0),(0,0,1),(0,1,0)⟩
  | 1 => ⟨(0,1,0),2,(1,2,0),(1,2,1),(2,2,0)⟩
  | 2 => ⟨(1,-1,0),1,(1,0,0),(1,0,1),(2,1,0)⟩
  | 3 => ⟨(0,-1,0),0,(0,0,0),(0,0,1),(1,0,0)⟩
  | 4 => ⟨(1,0,0),2,(2,1,0),(2,1,1),(2,2,0)⟩
  | 5 => ⟨(-1,1,0),1,(0,1,0),(0,1,1),(1,2,0)⟩
  | 6 => ⟨(0,0,-1),0,(0,0,0),(0,1,0),(1,0,0)⟩
  | _ => ⟨(0,0,1),1,(0,0,1),(0,1,1),(1,0,1)⟩

def A (i) := (cap i).face (directions .prism)

theorem supported : ∀ i, Cap.valid (directions .prism) (cap i) := by decide +kernel

theorem Ainj : Function.Injective A := by
  have diff : ∀ i j, i ≠ j → (cap i).diff (cap j) := by decide +kernel
  intro i j he
  by_contra hn
  exact (diff i j hn).ne (supported i) he

def inner := {p : P | p.1 ∈ Ioo (0:ℝ) 2 ∧ p.2.1 ∈ Ioo (0:ℝ) 2 ∧
  p.2.2 ∈ Ioo (0:ℝ) 1 ∧ p.1-p.2.1 ∈ Ioo (-1:ℝ) 1}

theorem insidePrism : inner ⊆ interior (poly .prism) := by
  rw [prism_eq]
  refine interior_maximal (fun p hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,
    Ioo_subset_Icc_self hp.2.2.1,Ioo_subset_Icc_self hp.2.2.2⟩) ?_
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).inter
        (isOpen_Ioo.preimage (continuous_fst.sub (continuous_fst.comp continuous_snd)))))

theorem compact : IsCompact (poly .prism) :=
  ((sums (directions .prism)).finite_toSet.image pt).isCompact_convexHull (𝕜 := ℝ)

theorem int_nonempty : (interior (poly .prism)).Nonempty :=
  ⟨(1,1,1/2),insidePrism (by norm_num [inner])⟩

theorem ball : Ball3 (poly .prism) := by
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (show Convex ℝ (poly .prism) from convex_convexHull _ _) int_nonempty compact.isBounded
  rw [compact.isClosed.closure_eq] at h
  exact ⟨(e.image _).trans (Homeomorph.setCongr h)⟩

theorem prism_atlas : Atlas Finset.univ A (fun i => (cap i).wall) (frontier (poly .prism)) := by
  refine ⟨?_,fun i _ => (supported i).flat,
    fun i _ => compact.isClosed.inter (supported i).flat.plane.closed,?_⟩
  · apply Subset.antisymm
    · intro p hp
      have pk := compact.isClosed.frontier_subset hp
      by_contra missing
      have ne (i : Side) : p ∉ (cap i).wall := fun h =>
        missing (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,pk,h⟩)
      have h0 := ne 0
      have h1 := ne 1
      have h2 := ne 2
      have h3 := ne 3
      have h4 := ne 4
      have h5 := ne 5
      have h6 := ne 6
      have h7 := ne 7
      apply hp.2
      apply insidePrism
      rw [prism_eq] at pk
      norm_num [cap,Cap.wall,plane,lin,pt] at h0 h1 h2 h3 h4 h5 h6 h7
      simp only [inner,solidPrism,mem_setOf_eq,mem_Icc,mem_Ioo] at pk ⊢
      grind -ring
    · intro x hx
      obtain ⟨i,_,hx⟩ := mem_iUnion₂.mp hx
      exact (supported i).mem.1 hx
  · intro i _ j _ eq
    exact Ainj (congrArg (fun H => poly .prism ∩ H) eq)

end Fedorov.Tricube
