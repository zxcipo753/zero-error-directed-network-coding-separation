# L275 · Zero-error capacity in directed network coding

**Qian Peng and Peiwei Wu**  
Sole corresponding author · [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

This is a Lean 4 formalization of *Zero-Error Capacity in Directed Network Coding: Separation from Vanishing Error and Discontinuity under Edge Removal*. The source manuscript is identified by the SHA-256 digest of `main.tex` in `manuscript.sha256`. The paper's citation metadata and license are supplied as `CITATION.cff` and `LICENSE`.

The closed theorem [`L275.all_results`](L275.lean) has type `L275.manuscript`. The four numbered results, the equal-rate and subdivision results, and the entropy converse are proved. No code, decoder, syndrome matrix, covering, capacity formula or entropy inequality has to be supplied by the caller. The statements of the converse results quantify over codes satisfying exact decoding.

## Reading the formalization

The source order is C, X, Y, K. In bits per use the vanishing-error region is the box from zero to (24, 12, 12, 24). The zero-error region adds the inequality
`2 r_C + 2 r_X + 2 r_Y + 3 r_K ≤ 167`. The maximal sums are 72 and 215/3. The maximal fractions of the corner on its ray are 1 and 167/168.

| Manuscript | Entry points | Content |
|---|---|---|
| Model and Theorem 1 | [SpecDefs](ZeroErrorNetCoding93/SpecDefs.lean), [GraphModel](ZeroErrorNetCoding93/GraphModel.lean), [MainTheorem](ZeroErrorNetCoding93/MainTheorem.lean) | 21 vertices, 41 edges, depth three. Closed operational regions, both maxima and separation. |
| Lemma 2 | [ZeroErrorConverse](ZeroErrorNetCoding93/ZeroErrorConverse.lean) | The five **image** sizes enter with exponents 1, 1, 2, 1, 3. Rectangle completion, matching, three key packing bounds, finite Hölder and the rate limit apply to arbitrary local maps. |
| Lemma 3 and the corner | [GF8Field](ZeroErrorNetCoding93/GF8Field.lean), [VanishingCode](ZeroErrorNetCoding93/VanishingCode.lean), `L275.full_corner` | For every positive n, a single matrix precedes the messages. All six non-T sinks decode exactly. Joint error is at most the matrix failure fraction, at most 2^(-n/27). The same code fails exact recovery at T. |
| Four face vertices | [BinaryCodes](ZeroErrorNetCoding93/BinaryCodes.lean), [Additivity](L275/Additivity.lean) | Actual length 2, 2, 2 and 3 codes and concatenations. Additivity of all five effective bottleneck outputs is checked for the general first three rows and the K row. |
| Equal rates on unit edges | [EqualRateUnitEdge](ZeroErrorNetCoding93/EqualRateUnitEdge.lean), [JointModel](L275/JointModel.lean), `L275.joint_result` | All 72 separate factors survive both code translations. The graph with 825 vertices and 1,608 unit edges attains 1 and 167/168. |
| Corollary 4 | [HelperEdge](ZeroErrorNetCoding93/HelperEdge.lean), [Refinements](L275/Refinements.lean) | Deleted and zero-capacity graphs, jump in maximal sum, exact distance 1/9, vanishing-error continuity. `matrix_policies` binds the fixed matrix or the 24 indexed matrices and translations before the helper capacity. The code in `indexed` is the actual augmented network code. |
| Appendix | [Entropy](L275/Entropy.lean) | `entropy_converse` proves the Shannon inequality on the five evaluated words. `log_counting_via_entropy` bounds each entropy by the logarithm of the image size. |

### Model and proof details

Each edge has a separate finite alphabet, capacity constraint and encoder. The encoder takes a source message or the words on the incoming edges of its tail. Each sink map accepts exactly its incoming words. The seven tests use the original demands. The denominator of the joint error is the size of the full product of the four nonempty message sets. Support requires one growing sequence of block lengths with simultaneous eventual lower bounds on all rates. The two regions then take topological closures. [SpecGate](ZeroErrorNetCoding93/SpecGate.lean) gives the ten original propositions in a specification layer separate from the proofs.

For an observation f of a uniform sample from N tuples, let s_f(x) count tuples with the same observation as x. The entropy proof uses
`H(f) = (log N − (Σ_x log s_f(x))/N) / log 2`.
It sums over pairs of tuples in the same (C,W,K) fiber with weight reciprocal to the fiber size. Both marginals are uniform. Crossed observations identify the two tuples using T and the missing-message decoders. Disjoint rectangles and the logarithm inequality give the resampling bound. The three key receivers and T_C then yield the claimed entropy inequality. This proof uses the local decoder consequences from the counting module and does not invoke Lemma 2.

The decoder at T selects a solution using only the observed points and syndrome. The restriction test proves uniqueness on the success event. The helper selects a successful index by finite choice, without requiring it to be the least one. The nine-bit code uses 512 labels with a common matrix. The five-bit code uses a 32-letter alphabet to encode 24 pairs. The existence proofs use classical choice and do not provide an executable matrix search or claim a minimum bit budget.

[Finite](L275/Finite.lean) also proves equivalence of vanishing individual and joint errors, the individual bound including error one, and the slope collision at zero abscissae. The deterministic model is the paper's operational model. The finite-coin reduction is proved directly. For arbitrary tapes, `tape_fix` works with their induced distribution on the finitely many possible bad-tuple counts. It assumes normalization, nonnegativity, common input count and realizability of positive-mass counts. No measure-theoretic construction of a tape space is needed by the region theorems.

### Provenance and scope

This self-contained bundle proves the four numbered results, the equal-rate and unit-edge subdivision results, the matrix-policy and additivity constructions, the direct Shannon entropy argument, and the finite-tape refinements, combining all mathematical results in one closed root theorem `L275.all_results : L275.manuscript`. No priority claim is made.

The completion flag refers to the paper's mathematical theorems. The companion program's finite experiments are separately script-checked. Its run against the intact source tables is in `companion.log`. The supplementary graph comparison in `graphcheck.py` checks the table and evaluation rows against the Lean source. Neither script supplies evidence to the kernel.

## Verification

Use an SSH session on a Linux worker with Lean 4.35.0, the pinned Mathlib checkout and its compiled dependencies, lean4export 3.1.0, the paranoid checker, Nanoda, Python 3.9 or later and xz. The scripts use six threads and require an SSH session. Binary digests are recorded in `logs/environment.log`. Replace WORKER_HOST with the remote destination. From a copy of this directory on the worker, run

```sh
ssh WORKER_HOST
cd $BUNDLE_DIR
sha256sum -c SHA256SUMS
bash build.sh
bash audit.sh
python3 graphcheck.py
python3 inspect_export.py
```

The cold build archives earlier build and log directories under `.prior`. Replays create new timing logs, so check the distributed manifest before rebuilding. The drivers explicitly disable both implicit-variable options, treat warnings as errors and use six Lean threads. The audit checks the dependencies of every compiled project declaration, including private names. It additionally prints axioms for selected public results. The module replay checks every project module. The two export checks consume the same read-only stream. The compressed archive is verified by decompression and SHA-256 comparison.

For a read-only check of the shipped export and logs, run `python3 inspect_export.py` from this directory. It checks the 16 statement readbacks, the explicit axiom reports, the compiled-name inventory, proof presence and the expanded export counts. The independent kernel logs are in `logs/paranoid.log` and `logs/nanoda.log`. The checks exercise four stages with two kernel implementations.
