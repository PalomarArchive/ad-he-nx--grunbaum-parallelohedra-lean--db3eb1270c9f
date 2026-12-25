module

public import Fedorov.Keys

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Fedorov.Semi

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem rowOK0 : ∀ j : TileIx, verified (0,j) := by decide +kernel
private theorem rowOK1 : ∀ j : TileIx, verified (1,j) := by decide +kernel
private theorem rowOK2 : ∀ j : TileIx, verified (2,j) := by decide +kernel
private theorem rowOK3 : ∀ j : TileIx, verified (3,j) := by decide +kernel
private theorem rowOK4 : ∀ j : TileIx, verified (4,j) := by decide +kernel
private theorem rowOK5 : ∀ j : TileIx, verified (5,j) := by decide +kernel
private theorem rowOK6 : ∀ j : TileIx, verified (6,j) := by decide +kernel
private theorem rowOK7 : ∀ j : TileIx, verified (7,j) := by decide +kernel
private theorem rowOK8 : ∀ j : TileIx, verified (8,j) := by decide +kernel
private theorem rowOK9 : ∀ j : TileIx, verified (9,j) := by decide +kernel
private theorem rowOK10 : ∀ j : TileIx, verified (10,j) := by decide +kernel
private theorem rowOK11 : ∀ j : TileIx, verified (11,j) := by decide +kernel
private theorem rowOK12 : ∀ j : TileIx, verified (12,j) := by decide +kernel
private theorem rowOK13 : ∀ j : TileIx, verified (13,j) := by decide +kernel
private theorem rowOK14 : ∀ j : TileIx, verified (14,j) := by decide +kernel
private theorem rowOK15 : ∀ j : TileIx, verified (15,j) := by decide +kernel
private theorem rowOK16 : ∀ j : TileIx, verified (16,j) := by decide +kernel
private theorem rowOK17 : ∀ j : TileIx, verified (17,j) := by decide +kernel
private theorem rowOK18 : ∀ j : TileIx, verified (18,j) := by decide +kernel
private theorem rowOK19 : ∀ j : TileIx, verified (19,j) := by decide +kernel
private theorem rowOK20 : ∀ j : TileIx, verified (20,j) := by decide +kernel
private theorem rowOK21 : ∀ j : TileIx, verified (21,j) := by decide +kernel
private theorem rowOK22 : ∀ j : TileIx, verified (22,j) := by decide +kernel
private theorem rowOK23 : ∀ j : TileIx, verified (23,j) := by decide +kernel
private theorem rowOK24 : ∀ j : TileIx, verified (24,j) := by decide +kernel
private theorem rowOK25 : ∀ j : TileIx, verified (25,j) := by decide +kernel
private theorem rowOK26 : ∀ j : TileIx, verified (26,j) := by decide +kernel
private theorem rowOK27 : ∀ j : TileIx, verified (27,j) := by decide +kernel
private theorem rowOK28 : ∀ j : TileIx, verified (28,j) := by decide +kernel
private theorem rowOK29 : ∀ j : TileIx, verified (29,j) := by decide +kernel
private theorem rowOK30 : ∀ j : TileIx, verified (30,j) := by decide +kernel
private theorem rowOK31 : ∀ j : TileIx, verified (31,j) := by decide +kernel
private theorem rowOK32 : ∀ j : TileIx, verified (32,j) := by decide +kernel
private theorem rowOK33 : ∀ j : TileIx, verified (33,j) := by decide +kernel
private theorem rowOK34 : ∀ j : TileIx, verified (34,j) := by decide +kernel
private theorem rowOK35 : ∀ j : TileIx, verified (35,j) := by decide +kernel
private theorem rowOK36 : ∀ j : TileIx, verified (36,j) := by decide +kernel

theorem allOK (i : Ix) : verified i := by
  rcases i with ⟨r,j⟩
  fin_cases r
  · exact rowOK0 j
  · exact rowOK1 j
  · exact rowOK2 j
  · exact rowOK3 j
  · exact rowOK4 j
  · exact rowOK5 j
  · exact rowOK6 j
  · exact rowOK7 j
  · exact rowOK8 j
  · exact rowOK9 j
  · exact rowOK10 j
  · exact rowOK11 j
  · exact rowOK12 j
  · exact rowOK13 j
  · exact rowOK14 j
  · exact rowOK15 j
  · exact rowOK16 j
  · exact rowOK17 j
  · exact rowOK18 j
  · exact rowOK19 j
  · exact rowOK20 j
  · exact rowOK21 j
  · exact rowOK22 j
  · exact rowOK23 j
  · exact rowOK24 j
  · exact rowOK25 j
  · exact rowOK26 j
  · exact rowOK27 j
  · exact rowOK28 j
  · exact rowOK29 j
  · exact rowOK30 j
  · exact rowOK31 j
  · exact rowOK32 j
  · exact rowOK33 j
  · exact rowOK34 j
  · exact rowOK35 j
  · exact rowOK36 j

end Fedorov.Semi
