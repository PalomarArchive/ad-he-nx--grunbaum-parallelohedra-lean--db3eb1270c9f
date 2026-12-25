# Sources and attribution

Adam Henriksson, [A counterexample to Grünbaum's conjecture on nonconvex parallelohedra](paper.pdf), revised 25 December 2026.

The manuscript and the accompanying Lean development are available under [CC BY 4.0](LICENSE). The manuscript contains the references and the disclosure of AI assistance.

## Source material

The reference text is the revised PDF. The [source inventory](provenance/sources.tsv) records the source path and the SHA-256 digests of the original and submitted Lean files. The original [toolchain](provenance/original-lean-toolchain), [Lake configuration](provenance/original-lakefile.toml) and [manifest](provenance/original-lake-manifest.json) are retained for comparison.

| Reviewed input | SHA-256 |
| --- | --- |
| Fedorov_Face_Groupings.pdf | `9673fc87db15b01dc11bb562f0c0c563ad87cb7a008f0cbaf66132575d19608a` |
| Fedorov_Face_Groupings_Preprint_and_Lean.zip | `3fba71584c2b481d22034649e871d1e69e8bfa56a280b1da0fa0b047604dc379` |

## Changes for the comparison

The modular proof in `Fedorov_Face_Groupings` was updated from Lean 4.24.0 to Lean 4.35.0. The source files use module headers, public imports and exposed definitions. [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) provide the comparison interface. The port updates the convexity and topology imports, arithmetic rewrites and cardinality lemmas. The displacement table and decoding tree have public definitions so their bodies can be checked across modules. The comparison for Section 5.5 combines the existence and lower bound for the same solid. The separate table check reads the displacement data directly from the Lean file.

The comparison fixes the five explicit convex models in the paper. It does not formalize the classification of all convex parallelohedra, the historical rhombic example or the generic displacement argument. The incidence condition permits disconnected unions of whole faces. The pairing condition requires connected patches. Coordinates for the semicross use quarter-unit lengths.
