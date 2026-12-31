# Zero-Error Capacity in Directed Network Coding: Separation from Vanishing Error and Discontinuity under Edge Removal

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [MIT license](LICENSE)

The [published manuscript and proof archive](https://doi.org/10.5281/zenodo.25705540) precede the refinements in this source revision. The first release was on December 26, 2026.

## Two capacity regions

In a noiseless directed acyclic network with four independent sources, seven sinks and unrestricted relay functions, the closed vanishing-average-error region is the box $0\le r\le b$ with $b=(24,12,12,24)$ in source order $(C,X,Y,K)$. Zero error adds exactly one inequality, $F(r)=2r_C+2r_X+2r_Y+3r_K\le167$.

| Optimum | Zero error | Vanishing average error |
| --- | ---: | ---: |
| Weighted rate $F(r)$ | 167 | 168 |
| Sum rate in bits per use | $215/3$ | 72 |
| Multiplier of $b$ | $167/168$ | 1 |

At fixed key and bottleneck word, exact decoding forces entire rectangles to be disjoint even when the observed pairs form only a matching. The three key receivers bound the sizes of the projections of these rectangles. Section 3 gives the counting proof and Appendix A gives the entropy proof. Section 4 protects slopes missing at coincident points over the field of eight elements. Section 5 attains the new face with four binary linear codes.

## The helper edge

The observer sees only $X,Y$ and sends one word to the relay for $X$. With the edge deleted the regions are the ones above. At every fixed capacity $\delta>0$, both closed regions consist of the nonnegative vectors satisfying

$$
r_C,r_K\le24,\qquad r_X\le12,\qquad r_Y\le12+\min(\delta,12),\qquad r_X+r_Y\le24.
$$

In Section 6, nine bits select a shift with a fixed matrix and five bits can select both a shift and a matrix. Section 7 lowers the sufficient budget to **four bits per block** (fifteen labels) with a single matrix, by using coordinates over fields of orders 8 and 16. In each case the payload of $n$ uses occupies $n+1$ uses, so the zero-error rates tend to $b$. Four bits are an upper bound. The obstruction for five or fewer labels in Section 7.2 assumes zero error, the full product of line sequences and abscissae, two point lists and bounded supplementary information. For unrestricted zero-error codes the minimum alphabet size for approaching the corner lies between two and fifteen.

## Lean 4 companion

[Download the source, export and checks](zero-error-directed-nc-lean4-v112.tar.gz). The archive includes instructions for checking the export and rebuilding the proofs. Its closed theorem `L275.all_results : L275.manuscript` covers Theorem 1, Lemma 2, Lemma 3 with the bound $2^{-n/27}$, and Corollary 4 with the nine- and five-bit policies. It includes the four boundary codes, the equal-rate and unit-edge reductions, and the entropy inequality. Separate theorems establish additivity of the five binary bottleneck maps.

The optimized probability estimate in Section 4 and the results in Section 7 have analytic proofs only. In particular, the four-bit policy, its restricted lower bound, and the exact positive-capacity regions and distances are outside the Lean theorem. The archive contains no assumption of a code or matrix achieving the stated rates.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later. The program uses only the standard library and integral or rational arithmetic.

```sh
OMP_NUM_THREADS=1 python3 -B -W error verify.py
```

A successful run ends with `PASS`. Keep `main.tex` beside the script for the table checks.

| Test | What is checked |
| --- | --- |
| Selected table entries and topology | Source rates and weights, graph and demand tables, field word lengths, binary parameters and lengths, helper routes and budgets. Reconstructs both graphs, checks depth and edge counts, and checks the 168-use equal-rate construction. |
| Binary codes | Input dependence, bit lengths and binary row-space containment for all 28 row–sink combinations. In each full-key row, deleting any one bit of $W$ prevents key recovery at $L_A$. |
| Field code | All 262,144 scalar inputs including the key, all six exact decoders, distinct-point interpolation, repeated-point ambiguity, unordered-pair packing and the rectangle count of 120 in 64 cells. |
| Erasures and coordination | Both moment constants, selected binomial sums, exact random-matrix rank probabilities and tail ratios, all 65,536 erasure masks of one 16-symbol test matrix, a slope collision, the nine-bit exponent, all 4,096 differences in a one-use shift example and the five-bit union bound for $n=1,2,3,4,8$. |
| Mixed fields and the augmented region | The 15 matchings on 16 labels and their restriction to 15 labels, the packing inequality, the sum over dependent witnesses, budgets and rank estimates at lengths 1 through 120, and the disjoint coordinate groups for lengths 58 through 120. All scalar point identities over the field of order 16 and selected points of the rate segment and distance bounds are checked separately. |
| Small nonlinear codes | After normalizing the $A,B$ labels and filtering by the four non-key sinks, 212,992 assignments remain. Among them, 112 are feasible and 32 attain equality in Lemma 2. |

The finite checks do not prove the all-alphabet converse, construct the asymptotic matrix or shift families, or establish the closures. These arguments appear in the paper. The test matrix and the one-use example are separate finite controls. The table checks cover data and lengths. The algebraic formulas are implemented independently in the script.

## File integrity and source build

The [manifest](SHA256SUMS.txt) records the distributed files. Check the hashes before rebuilding.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The source includes the bibliography and figure. With Tectonic installed, build in a separate directory.

```sh
mkdir -p build
tectonic --keep-logs --outdir build main.tex
```

## Changes in this revision

The manuscript determines both regions of the augmented network at every positive helper capacity, gives their exact distances from the regions at deletion, and reduces the sufficient coordination budget from five bits to four. It also gives matching upper and lower estimates for the failure probability of the binary restriction test.
