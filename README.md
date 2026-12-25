# A counterexample to Grünbaum's conjecture on nonconvex parallelohedra

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

Grünbaum asked whether every sphere-like polyhedron that tiles space by translation and has no two coplanar faces admits a particular grouping of its faces. The groups must consist of whole faces, occur in translated pairs and form the boundary complex of one of the five convex parallelohedra classified by Fedorov.

A nonconvex polyhedral ball with 14 integer vertices, 25 straight edges and 13 faces in distinct planes gives a counterexample. Its translates by the lattice $2\mathbb Z\times\mathbb Z\times\mathbb Z$ tile three-dimensional space. Even without the pairing requirement, no grouping of its faces gives any of the five boundary complexes.

The obstruction comes from pathwidth. The graph of any proposed grouping of convex polyhedral type has pathwidth at most three. Each of the five Fedorov graphs contains the cube graph as a minor. The cube graph has pathwidth four, and taking a minor cannot increase pathwidth.

The counterexample concerns the necessity of the grouping condition for general polygonal faces. The converse implication and the special case of congruent rhombi remain separate questions.

## Main statements

| Declaration | Statement |
| --- | --- |
| `Fedorov.theorem1` | The integer tile admits neither a grouping of Fedorov type nor a pairing by translations. |
| `Fedorov.proposition1` | A second counterexample has 21 vertices and 38 triangular faces with rational coordinates. |
| `Fedorov.proposition2` | A tile with 2,368 faces admits a translated pairing, and every such pairing has at least twenty pairs of patches. |
| `Fedorov.minimum_twenty_pairs` | Twenty pairs suffice for that same tile. |

## Proof

[Theorem 1](Fedorov/Theorem1.lean) assembles the geometric properties of the integer tile. [Arcs](Fedorov/Arcs.lean) and [Grouping](Fedorov/Grouping.lean) relate the whole-face condition to the pathwidth bound. [Graph](Fedorov/Graph.lean) gives the cube minors and [Cube](Fedorov/Cube.lean) proves both pathwidth bounds.

The other two constructions are in [Proposition 1](Fedorov/Proposition1.lean) and [Proposition 2](Fedorov/Proposition2.lean). For the latter, [Sharpness](Fedorov/Sharpness.lean) groups the faces with the same oriented translation and proves that the resulting patches are connected. The [comparison theorem](Solution.lean) combines this pairing with the lower bound on the same solid.

## Verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The results have not been independently reviewed.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
lake env lean --trust=0 Audit.lean
python3 tools/check_noise.py
```

[Challenge.lean](Challenge.lean) states the comparison targets independently. Its `sorry` placeholders mark the statements to be proved. [Solution.lean](Solution.lean) imports the proofs and prints their axiom dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, `bash scripts/verify-comparator.sh` runs the local comparison. The [GitHub workflow](.github/workflows/preflight.yml) runs Palomar’s full preflight. See [Sources and attribution](NOTICE.md) for the original files and the changes to the proof library.

#### Preprint versions

[Zenodo v2](https://zenodo.org/records/25617014) · [Zenodo v1](https://zenodo.org/records/24386839)
