# Zero-Error Capacity in Directed Network Coding: Separation from Vanishing Error and Discontinuity under Edge Removal

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and Peiwei Wu

Sole corresponding author · [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint v1.2.1](https://doi.org/10.5281/zenodo.25818822) · [All versions](https://doi.org/10.5281/zenodo.25657357) · [Release source](https://github.com/zxcipo753/zero-error-directed-network-coding-separation/tree/v1.2.1) · [Challenge](DirectedCodingChallenge.lean) · [Solution](DirectedCodingSolution.lean) · [Proof library](DirectedCoding.lean) · [MIT license](LICENSE)

## The result

Can a noiseless directed network lose rate if **every** input must decode correctly? On this network it does. Four independent uniform messages originate at distinct vertices. Each relay may apply arbitrary functions to entire blocks. The graph has 21 vertices, 41 directed edges, seven sinks and longest path length three.

In source order $(C,X,Y,K)$ let $b=(24,12,12,24)$ and $F(r)=2r_C+2r_X+2r_Y+3r_K$. Rates are in bits per network use.

| Criterion | Closed region | Maximum sum | Largest $\lambda$ on $r=\lambda b$ |
| --- | --- | ---: | ---: |
| Vanishing average block error | $0\le r\le b$ | $72$ | $1$ |
| Zero error | $0\le r\le b$ and $F(r)\le167$ | $215/3$ | $167/168$ |

This is a **four-source scalar nonlinear separation**. Here “scalar” counts one message at each source site. Block lengths grow without bound and maps may mix every coordinate. The development proves no vector-linear capacity theorem. The binary witnesses on one face give no converse specific to a linear class.

For network information theorists studying distributed coding, the difficulty is that discarding a sparse set of bad tuples can destroy the Cartesian product of independent message sets. Even a proof that one code resists this repair would leave open what redesigned relays can do. Every zero-error code on this graph satisfies the same counting bound, even after all relays are redesigned. A vanishing-error construction on the same graph reaches $F(b)=168$, above the exact bound of 167. The augmented graph lets researchers studying edge removal compare the two error criteria as the capacity of one link tends to zero.

## Relation to earlier work

* [Langberg and Effros (2011), §II and Theorems 1–2](https://doi.org/10.1109/ALLERTON.2011.6120342) ask about equality and establish it for colocated sources and index coding. The four sites here are distinct. The library also implements their equal-rate convention by placing several independent messages at each site. [Their 2020 Theorem 3.1(a)](https://doi.org/10.1109/TIT.2019.2949803) already explains how a separation implies a zero-error edge-removal jump on a related instance. Section 6 of this preprint constructs the graph directly, bounds the index size in bits per block and computes the corner’s exact distance after deletion.
* [Kaced and Romashchenko (2011), Theorem 2](https://doi.org/10.1109/ISIT.2011.6033889) and [their 2013 paper, Theorem 1 (I3), §§IV-B and V-A](https://doi.org/10.1109/TIT.2013.2274614) supply the conditional resampling idea and the line–parabola example. Here the bottleneck words $A(C,X)$ and $B(C,Y)$ are conditionally independent given C. Exact decoding at sink T forces $H(C\mid A,B)=0$. Resampling uses $(W,K)$ as the fourth variable. Three receivers demanding the original message K supply the extra packing constraints. The construction uses a monic quadratic and a binary syndrome at coincident points. The general conditional inequality and the almost-entropic construction are outside the claims.
* [An adder-relativization barrier for zero-error network coding and edge removal, §I-A, items 1–3](https://infotheorycollab.github.io/papers/network-coding-adder-relativization.html) obtains a gap on six vertices when one relay must factor its output through an integer adder. Free relays there attain symmetric rate $1/2$ even at zero error. Its eight-vertex extension motivates the placement of a coordinator and the covering idea credited in §6. Here all relays are free and the coordinator observes only X and Y.

These comparisons explain the contribution of Peng and Wu’s preprint. Novelty and priority are unknown.

## Reading the operational model

[SpecDefs](DirectedCoding/Network/SpecDefs.lean) gives every occurrence of a source or bottleneck observation its own directed edge. Each source edge can carry its own function of the message, up to the corresponding capacity in $b$. Each bottleneck goes from its encoder to a forwarding vertex. Each outgoing copy has that bottleneck's capacity and its own encoder.

| Bottleneck | Source sites feeding the encoder | Capacity | Sinks receiving a downstream word |
| --- | --- | ---: | --- |
| A | C, X | 26 | T, L_A |
| B | C, Y | 24 | T, L_B |
| U | C, X, Y | 12 | L_A, L_B |
| V | X, Y | 21 | L_C |
| W | C, X, Y, K | 24 | T_X, T_Y, T_C, L_A, L_B, L_C |

T demands C, X and Y. Each of T_X, T_Y and T_C demands its subscripted message and gets direct edges from the other three sites. The three L sinks demand K. L_C also gets a direct edge from C. A forwarding vertex can send different functions of its single incoming word.

A deterministic length-$n$ code has nonempty finite message sets and separate finite edge alphabets. Each capacity-$u$ edge permits at most $2^{nu}$ words. An encoder sees its source message or exactly the incoming edge words at its tail. The fraction of tuples on which **any** demand fails is the average error. For a message set of size $N_i$ at positive length $n$, write $r_i^{(n)}=(\log_2 N_i)/n$. Support of a nonnegative vector $r$ requires one strictly increasing sequence of positive lengths on which each rate has lower limit at least $r_i$. Exact support requires success on every tuple in every block of the sequence. Vanishing support requires the joint error to tend to zero. Both regions take topological closures.

## Ten statements compared

The [configuration](comparator.json) lists the following ten theorem names, each prefixed by `DirectedCoding.`, in this order. It selects no definitions. The Challenge imports only Mathlib. Its ten intentional proof holes consist of two inverse laws near the start and eight mathematical statements at the end. The [Solution](DirectedCodingSolution.lean) proves the latter and imports the former through the proof library. It converts graph cardinalities to existence of bijections with finite initial segments.

| Declaration | Preprint | What the statement checks |
| --- | --- | --- |
| `separation` | Theorem 1 | Graph size and exact depth, both region equalities, membership of $b$ only at vanishing error, both ray intervals from zero through the stated maxima and both attained sum optima. |
| `counting_converse` | Lemma 2 | For every finite exact code, $N_C^2N_X^2N_Y^2N_K^3\le N_A N_B N_U^2 N_V N_W^3$. The five right-hand counts are actual image sizes before forwarding. For $n>0$, $F(r^{(n)})\le167$. The closed zero-error region lies in the cut box. |
| `syndrome_existence` | Lemma 3 | For each $n>0$ there exists a binary $2n\times12n$ matrix whose restriction fails on at most a $2^{-n/27}$ fraction of all ordered pairs of length-$4n$ abscissa vectors over the eight-element alphabet. |
| `corner_codes` | §4 | At each positive length some code has message sizes $2^{nb_i}$. The six non-T sinks decode pointwise and joint error is at most $2^{-n/27}$. The whole box has support before closure and equals the closed vanishing-error region. |
| `face_codes` | §5, Table 3 | Exact codes of lengths 2, 2, 2, 3 have bit lengths (47,24,24,48), (48,23,24,48), (48,24,23,48), (72,36,36,71). The whole cut box has exact support before closure and equals the closed zero-error region. No linearity predicate occurs in this statement. |
| `edge_removal` | Corollary 4 | Geometry of both modified graphs, both helper budgets, the zero-error sum jump, the sharp distance and the vanishing-error bounds below. |
| `matrix_covers` | §6 | For positive $n$ every matrix satisfying Lemma 3 admits 512 shifts covering all differences. A second family, with three matrices for each of eight constant shifts, covers every difference for any $n$. |
| `entropy_converse` | Appendix A | For every exact code, twice the sum of the C, X, Y message entropies plus three times the K entropy is at most $H(A)+H(B)+2H(U)+H(V)+3H(W)$ in bits. |
| `Network.SpecDefs.Source.equivFin_left_inv` | §§1–2, source order | For every source $s$, converting $s$ to its index and back returns $s$. |
| `Network.SpecDefs.Source.equivFin_right_inv` | §§1–2, source order | For every $i$ in `Fin 4`, converting $i$ to a source and back returns $i$. |

The last two targets justify the indexing convention used in sums and counts, $C,X,Y,K\leftrightarrow 0,1,2,3$. The [library definitions](DirectedCoding/Network/SpecDefs.lean#L37) give explicit inverse proofs despite the older module comment describing a proof-free file. `Vertex.equivSum` separately distinguishes sources, encoders, forwarding vertices and sinks, in that order. Its inverse laws are proved inline. The finite count and entropy bounds allow $n=0$, when edge alphabets have at most one word. No rate conclusion requires division by zero.

### Why the two error criteria differ

[The counting argument](DirectedCoding/Network/ZeroErrorConverse.lean) completes rectangles of possible A and B outputs. T makes rectangles for different C values disjoint. Within a fixed K,W fiber, the missing-message demands give matchings and a size bound. The three key demands pack projections. Cauchy–Schwarz and a finite Hölder bound then give Lemma 2. Empty fibers contribute zero.

[The field construction](DirectedCoding/Network/VanishingCode.lean) sends two points on a line over the field of eight elements. A monic quadratic lets six sinks decode exactly. For T, the syndrome must distinguish slopes supported on the positions where the abscissae coincide. The test asks whether every binary kernel vector supported there is zero. The encoder and decoder fix the matrix before the messages are drawn. Failure of the test need not cause a decoding error on every such tuple. At $X=Y=0$ the syndrome cannot distinguish all slopes. The library theorem [`full_corner`](DirectedCoding.lean#L15) identifies the actual field code, bounds its error by the matrix failure fraction and proves it fails exact decoding. The selected `corner_codes` asserts existence with the stated performance. A product restriction argument reaches lower rates. [The binary codes](DirectedCoding/Network/BinaryCodes.lean) use separate witnesses and concatenate them to fill the zero-error region.

**Lemma 3 uses 3/2.** The proved error bound is $2^{-n/27}$. For a coincidence count $j$ set $t=j-2n/3$. For $1<a<8$, the union bound on failure is at most $\min(1,8^t)\le a^t$. Averaging over $j\sim\mathrm{Binomial}(4n,1/8)$ gives $((7+a)/8)^{4n}a^{-2n/3}$. Choosing **7/5** gives the analytical improvement $2^{-n/24}$ because $2(21/20)^{96}(5/7)^{16}<1$. This last calculation is an analytical observation here. The preprint and Lean both use $2^{-n/27}$.

[The entropy proof](DirectedCoding/Entropy.lean) computes the entropy of an observation by subtracting its mean log fiber size from the log of the input count, in bits under the uniform product law. It resamples pairs in a common (C,W,K) fiber with reciprocal fiber-size weights. After normalization each tuple marginal is uniform. Crossed observations and the key receivers give the entropy inequality without invoking the counting bound. The proof shares local decoder facts with the counting argument. The library further bounds the word entropies by log image sizes and derives the logarithmic counting inequality.

### What the helper changes

In [the augmented graph](DirectedCoding/Network/HelperEdge.lean), a relay r takes over the six outgoing edges of X. A new X source feeds r and an observer g, which also sees Y. These three new inputs have capacity 12. The sole output of g is a capacity-$\delta$ edge to r. The graph has 23 vertices, 45 edges and depth five. Every edge advances through the layers of sources, g, r, encoders, forwarding vertices and sinks, possibly skipping layers. Deletion leaves 44 edges and depth four. At capacity zero the helper can send only a constant, and both regions equal the corresponding deleted and base regions.

A cover fixes all shifts and matrices before seeing the difference $z=X-Y$. For every $z$ some index $j$ makes the matrix injective on vectors supported at the zeros of $z+t_j$. Repetitions in the list are allowed. The observer needs only X and Y to choose $j$. The relay substitutes $X+t_j$ on its branch and routes the index through A and W so that T and T_X can undo the shift.

For $n>0$ the payload takes $n+1$ uses. If $\delta(n+1)\ge9$, a 512-letter helper alphabet suffices with one fixed matrix. If $\delta(n+1)\ge5$, a 32-letter alphabet suffices to identify one of 24 shift–matrix pairs. The actual rates are $nb/(n+1)$. The two compared theorems state the operational witnesses and the cover properties separately. [The policy proofs](DirectedCoding/Refinements.lean) tie them together using the indexed encoder, with the matrix family and shifts chosen before the capacity. The paper picks the first successful index. The proof uses classical choice of any successful index. It proves sufficiency without an executable search or a minimality claim.

Every fixed positive capacity restores $b$ in the zero-error closure and raises the maximum sum from $215/3$ to $72$. The distance from $b$ to the deleted zero-error region is exactly $1/9$ in maximum norm. Every point in the deleted zero-error region loses at least $1/9$ in some coordinate. Reducing all four entries by $1/9$ attains equality because the weights sum to nine. For vanishing error and $\delta\ge0$, the augmented region contains the box. Rates stay nonnegative with $r_C,r_K\le24$, $r_X\le12$, $r_Y\le12+\delta$ and $r_X+r_Y\le24$. Clipping Y at 12 gives a point in the deleted vanishing-error region within $\delta$ in maximum norm.

## Library scope and provenance

[The single root conjunction](DirectedCoding.lean) is `DirectedCoding.all_results : DirectedCoding.manuscript`. It includes the ten [specification statements](DirectedCoding/Network/SpecGate.lean), the fixed field-code assertion, the entropy bound, both policy constructions, the deleted/base equalities and the combined equal-rate subdivision result. The ten components of `VerifiedBundleStmt` and the ten Comparator targets are different lists. The full root is a library theorem outside the selection.

* [Grouping and subdivision](DirectedCoding/Network/EqualRateUnitEdge.lean) and the [joint model](DirectedCoding/JointModel.lean) place 24, 12, 12 and 24 independent messages at the respective source sites. Each of the 72 factors must meet a common asymptotic rate. Replacing each original edge of integer capacity $u$ by $u$ two-hop unit paths gives 825 vertices and 1,608 edges. Packing and splitting preserve both common-rate regions. The greatest common rates are 1 and 167/168 for vanishing and zero error, respectively. The root includes this combined result. Comparator does not select it.
* [Additivity.lean](DirectedCoding/Additivity.lean) proves separate helper properties for the five effective words of each binary construction. Those identities, Section 7 of v1.2.1 (coincidence of both closed regions for every positive helper capacity $\delta>0$ and a four-bit, 15-shift single-matrix construction), the analytic $7/5$ moment bound for Lemma 3, and the finite enumeration in the release's [verify.py](https://zenodo.org/records/25818822/files/verify.py) lie **outside the single root conjunction**. The executable experiments supply no Lean proof.
* [Finite.lean](DirectedCoding/Finite.lean) also treats individual versus joint errors and the individual bound at error one. The finite independent-coin reduction is proved in [GraphModel](DirectedCoding/Network/GraphModel.lean). For arbitrary tapes the separate reduction assumes a normalized nonnegative law of failure counts on a common input size, with each positive-mass count realizable. It does not construct a probability space of tapes.

Peng and Wu developed the framework and proof strategy and reviewed and revised the manuscript and formalization scope. They credit Antigravity and Codex jointly for proof exploration, Lean work, verification scripts and drafting. Codex prepared the comparison modules and metadata and performed a static review against the manuscript and proof sources. No independent human peer review is claimed.

This edition builds on the authors’ [v1.2.1 companion](https://zenodo.org/records/25818822/files/zero-error-directed-nc-lean4-v112.tar.gz) (byte-identical to the tarball in [v1.1.2](https://doi.org/10.5281/zenodo.25705540)). It reorganizes 17 modules under `DirectedCoding`, names two previously inline inverse proofs, and omits the non-module drivers `Audit.lean` and `Statements.lean`. The archive records an earlier manuscript digest (`8721d7d58e660e83e80ad337a946173695fd3fc27f9eb19ac4045bb810ca300b` in v1.1.2). The references above align the four numbered results of v1.2.1 with the [release text](https://github.com/zxcipo753/zero-error-directed-network-coding-separation/blob/v1.2.1/main.tex) having SHA-256 `03706b9fea596a79bb40ff120347c8e2164b130936a79d4dea6705b45c58e793`. See [formalization.yaml](formalization.yaml) for source relationships and limitations.

## Verification boundary

Lean 4.35.0 and the [manifest](lake-manifest.json) fix the build inputs. The strict default targets are `DirectedCoding` and `DirectedCodingSolution`. Only the separately built Challenge sets `weak.warn.sorry = false`. Its ten proof holes can be counted directly in the source. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The companion’s build and replay logs concern its original tree.

A separate Colab log attributed to commit `c9fc412a03a9d2d6782acf5524281459a2f18e1f` lists all ten theorem names in both exports and reports acceptance by six kernels with Comparator exit 0. The log records 19,495 verified declarations for each of con-ron and con-leche and 19,492 checked by lean4lean. It also reports acceptance by the Lean default and paranoid kernels and by nanoda. It explicitly warns that the sandbox was disabled and does not record a commit hash. This is preliminary evidence for the comparison files. The present documentation review was static. No protected Palomar run or registry decision is claimed.

On a compatible verification host, the separate steps are

```sh
lake --wfail build
lake build DirectedCodingChallenge
lake comparator --config=comparator.json
```

The repository source is distributed under the [MIT license](LICENSE).
