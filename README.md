# Universal fourth-torsion three-character profiles

This candidate replaces the mathematical scope of a fixed eight-character
table by a structural classification across finite abelian groups. It is a
new candidate, not a revision of a registered Palomar result.

## Mathematical question and research interest

For a finite abelian group G and a three-element support, study the full
complex distribution of chi(a)+chi(b)+chi(c), rather than only its norm.
These are the character sums relevant to abelian directed Cayley spectra.
The compared claims are about character sums; a separate matrix-eigenvalue
identification is not selected. The research content offered for editorial
assessment is an exhaustive finite classification, with reduction and
realization, covering infinitely many ambient groups and separating full
complex profiles from their coarser squared-magnitude distributions.
This account explains the intended audience; it is not an assertion that
Palomar has accepted its significance or that the result is novel.

## Nine compared theorems

1. phase_profile_count: 23 normalized profiles on separating subgroups of C4^3.
2. loop_free_phase_profile_count: 18 when every coordinate is nontrivial.
3. phase_grid_faithful: every sum lies in the real-major 49-bin grid, which faithfully distinguishes complex values.
4. ambient_phase_reduction: every distinct triple individually killed by four
   in any finite abelian G reduces to a separating phase subgroup, with exact
   frequencies at every complex value. No global exponent hypothesis on G.
5. phase_profile_realization: every separating subgroup is realized on its
   finite character dual by three distinct elements killed by four.
6. loop_free_phase_profile_realization: a nontrivial-coordinate subgroup has
   such a realization with no neutral entry. Different coordinates may have
   different nontriviality witnesses. Zero complex values are not excluded.
7. frequency_embedding_invariance: embeddings preserve normalized frequencies
   for every complex value and any triple, without torsion or distinctness.
8. difference_order_cases: distinct triples with fourth-torsion differences
   have difference-subgroup order d in {4,8,16}.
9. power_multiplicity_formulas: counts at squared norms 1,5,9 are respectively
   N/2+N/d, N/2-2N/d, N/d. The divisions are real, and N is the ambient order.

Frequencies divide counts by |G|, not complex values by the degree three.
The full complex catalogue needs torsion of the entries themselves; torsion
of differences alone is sufficient only for the squared-magnitude formulas.
The faithful grid and the reduction/realization together explain why the
intrinsic 23/18 counts are the corresponding universal profile counts.
Realization is across suitable finite groups, not in every fixed group.

## Provenance and limits

All substantive proof modules are included. Classical finite character
orthogonality, separation, duality, extension and uniform fibres are reused.
The finite certificate checks 129 subgroups and 8256 adjoining transitions
in Lean's kernel. It is not accepted merely because a script generated it.
This is AI-assisted work authorized by Alexandre Couret under MIT.
No independent human review or originality audit has been completed.
No rank-dependent catalogue, graph-isomorphism theorem or number-theoretic
asymptotic assertion is selected. Existing Palomar records are not modified.

## Reproduction

Lean v4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 are pinned.
From the repository root, build both modules with the pinned dependencies.

```sh
lake exe cache get Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality Mathlib.Tactic Mathlib.GroupTheory.Index Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Powerset Mathlib.Data.ZMod.Basic Mathlib.Data.Complex.Basic
lake build Challenge Solution
lake comparator --config comparator-fourier.json
```

The comparator checks the declarations listed in `comparator-fourier.json`. Challenge has intentional
proof holes; Solution and its transitive proof imports must use only
propext, Classical.choice and Quot.sound. The complete pinned Palomar
workflow is the predictive mechanical check, distinct from official intake,
editorial review and permanent registration.
