module

public import Fedorov.TricubeFaces
public import Fedorov.TricubeTiling

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A positive test of the boundary-isomorphism definition. Grouping and
translation pairing are genuinely different requirements. -/
noncomputable section
namespace Fedorov.Tricube
open Set Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

theorem Binj : Function.Injective B :=
  fun _ _ he => atlas.inj (Finset.mem_univ _) (Finset.mem_univ _) he

theorem isomorphism : WholeFaceIsomorphism (frontier K) := by
  let c := fun C => (Function.invFun B C).val
  have act (i) : c (B i) = i.val := congrArg Fin.val (Function.leftInverse_invFun Binj i)
  have single (i : Side) : patch (Faces (frontier K)) c i.val = B i := by
    ext x
    constructor
    · rintro ⟨C,hC,e,hx⟩
      rw [atlas.faces] at hC
      obtain ⟨j,_,rfl⟩ := hC
      rw [act] at e
      exact Fin.ext e ▸ hx
    · intro hx
      exact ⟨_,by rw [atlas.faces]; exact ⟨i,Finset.mem_univ _,rfl⟩,act i,hx⟩
  have eq : E '' frontier (poly .prism) = frontier K := by rw [E.image_frontier,E_body]
  let φ := (E.image (frontier (poly .prism))).trans (Homeomorph.setCongr eq)
  refine ⟨.prism,φ,c,?_⟩
  intro C hc
  have sub := hc.1
  rw [prism_atlas.faces] at hc
  obtain ⟨i,_,rfl⟩ := hc
  refine ⟨i.val,?_⟩
  rw [single,← E_faces]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨x.val,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,sub hx⟩,hx,rfl⟩

/-- Neither of the long vertical rectangles can fit in any other face. -/
theorem rectangles {i j : Side} (hi : i = 0 ∨ i = 3) (u : P)
    (tr : (fun x => u+x) '' B i ⊆ B j) : i = j := by
  have use (v : P) (h : v ∈ B i) : u+v ∈ B j := tr ⟨_,h,rfl⟩
  rcases hi with rfl|rfl
  · have a := use (0,0,0) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    have b := use (0,2,0) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    have c := use (0,0,1) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    fin_cases j <;> norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run,sub_eq_zero,
      or_and_right,exists_or] at a b c ⊢ <;> grind -ring
  · have a := use (0,0,0) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    have b := use (2,0,0) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    have c := use (0,0,1) (by norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run])
    fin_cases j <;> norm_num [B,panels,Semi.Panel.area,pt,Order.rev,Order.run,sub_eq_zero,
      or_and_right,exists_or] at a b c ⊢ <;> grind -ring

theorem unpaired (J : Type) : ¬ Nonempty (Pairing (frontier K) J) := by
  rintro ⟨p⟩
  obtain ⟨m,_,hm⟩ := p.mates atlas
  obtain ⟨he,h⟩ := hm 0
  have eq := rectangles (Or.inl rfl) _ h.subset
  rw [← eq] at he
  have bad (k : J × Bool) : k ≠ Pairing.flipSide k := by
    rcases k with ⟨j,b⟩; cases b <;> simp [Pairing.flipSide]
  exact bad _ he

theorem nonconvex : ¬ Convex ℝ K := by
  intro h
  have bad := h (show ((2,1,0) : P) ∈ K by norm_num [K])
    (show ((1,2,0) : P) ∈ K by norm_num [K])
    (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [K] at bad

theorem result : Polyhedral K ∧ Ball3 K ∧ ¬ Convex ℝ K ∧ FullRank L ∧ Tiles L K ∧
    DistinctDisks (frontier K) ∧ Faces (frontier K) = PolygonFaces (frontier K) ∧
    (Faces (frontier K)).ncard = 8 ∧ WholeFaceIsomorphism (frontier K) ∧
    ∀ J : Type, ¬ Nonempty (Pairing (frontier K) J) := by
  refine ⟨polyhedral,by rw [← E_body]; exact image_ball ball E,nonconvex,rank,tiles,
    atlas.disks (fun i _ => disks i),atlas.polygon_faces (fun i _ => polygon i),?_,
    isomorphism,unpaired⟩
  rw [atlas.faces,InjOn.ncard_image atlas.inj,ncard_coe_finset,Finset.card_univ]
  exact Fintype.card_fin 8

end Fedorov.Tricube
