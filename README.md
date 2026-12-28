# Zero-Error Capacity in Directed Network Coding: Separation from Vanishing Error and Discontinuity under Edge Removal

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [MIT license](LICENSE)

## Result

A noiseless directed acyclic network with four independent sources, seven sinks and arbitrary relay functions has different closed capacity regions under zero and vanishing average block error. In source order $(C,X,Y,K)$, let $b=(24,12,12,24)$ and $F(r)=2r_C+2r_X+2r_Y+3r_K$. Vanishing error permits every rate in the box $0\le r\le b$. Zero error adds exactly one constraint, $F(r)\le167$.

| Optimum | Zero error | Vanishing average error |
| --- | ---: | ---: |
| Weighted rate $F(r)$ | 167 | 168 |
| Sum rate in bits per use | $215/3$ | 72 |
| Multiplier of $b$ | $167/168$ | 1 |

The proof of Theorem 1 starts with a count of disjoint rectangles at every block length. Section 4 sends two points on a line over the field of eight elements and protects the missing slopes with a binary syndrome. Section 5 gives four binary linear codes that attain the zero-error boundary. Appendix A derives the same converse by conditional resampling.

Corollary 4 concerns **zero-error edge removal**. In an augmented graph, one observer of $X,Y$ sends a bounded index to the relay handling $X$. Nine bits select a shift for a fixed matrix. Five bits suffice when the index can also select the matrix. The payload for $n$ uses occupies $n+1$ uses, giving rates $nb/(n+1)$. Any fixed positive helper capacity therefore restores $b$ in the zero-error closure. Deletion removes that point. The vanishing-error region is continuous at deletion for this graph.

## Reproduce the finite checks

Run from this directory with Python 3.8 or later. The program uses only the standard library and integral or rational arithmetic.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

A successful run ends with `PASS`. Keep `main.tex` beside the script for the table checks.

| Test | What is checked |
| --- | --- |
| Printed data and topology | Source rates and weights, graph and demand tables, field word lengths, binary parameters and lengths, helper routes and budgets. Reconstructs both graphs, checks depth and edge counts, and checks the 168-use equal-rate construction. |
| Binary codes | Input dependence, bit lengths and binary row-space containment for all 28 row–sink combinations. In each full-key row, deleting any one bit of $W$ prevents key recovery at $L_A$. |
| Field code | All 262,144 scalar inputs including the key, all six exact decoders, distinct-point interpolation, repeated-point ambiguity, unordered-pair packing and the rectangle count of 120 in 64 cells. |
| Erasures and coordination | Exact moment constant, selected binomial sums, all 65,536 erasure masks of one 16-symbol test matrix, a slope collision, the nine-bit exponent, all 4,096 differences in a one-use shift example and the five-bit union bound for $n=1,2,3,4,8$. |
| Small nonlinear codes | After normalizing the $A,B$ labels and filtering by the four non-key sinks, 212,992 assignments remain. Among them, 112 are feasible and 32 attain equality in Lemma 2. |

The finite checks do not prove the all-alphabet converse, construct the asymptotic matrix or shift families, or establish the closures. These arguments appear in the paper. The test matrix and the one-use example are separate finite controls. The table checks cover data and lengths. The algebraic formulas are implemented independently in the script.

## Check the files and rebuild the paper

Check the seven supplied files against [the manifest](SHA256SUMS.txt) before rebuilding. A different TeX distribution may produce a different PDF byte stream.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The source includes the bibliography and figure. With pdfLaTeX and the usual LaTeX packages installed, build into a separate directory.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -output-directory=build main.tex || exit 1
done
```

The resulting paper is `build/main.pdf`.


## Lean 4 Formalization Archive (`v1.1.2`)

The verified Lean 4 companion archive (`zero-error-directed-nc-lean4-v112.tar.gz`, attached to release `v1.1.2` and archived on Zenodo, with full Lean sources also in `lean4/`) formalizes the complete mathematical content of the paper in a single closed root theorem (`L275.all_results : L275.manuscript`), covering Theorem 1, Lemmas 2 and 3, the four binary face codes, the combined 72-message equal-rate and 825-vertex/1,608-unit-edge subdivision results, Corollary 4 (including both the nine-bit fixed-matrix and five-bit indexed-matrix helper policies), and the independent Shannon-entropy converse of Appendix A (`22,330` declarations checked in `nanoda_bin`, `0` errors, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`). The finite diagnostics remain in `verify.py`.
