module

public import DirectedCoding.Network.SpecDefs

@[expose] public section

namespace DirectedCoding.Network.SpecGate

open DirectedCoding.Network.SpecDefs

/-!
# Pure Specification Gate (`DirectedCoding.Network.SpecGate`)

Ten closed statements for the principal results of the manuscript
*Zero-Error Capacity in Directed Network Coding: Separation from Vanishing Error
and Discontinuity under Edge Removal* (`main.tex`), plus `VerifiedBundleStmt`.

Imports ONLY `DirectedCoding.Network.SpecDefs` (zero proof modules, zero `theorem`/`lemma`
declarations).
-/

/-- Combinatorial DAG structure of `G` (21 vertices, 41 edges, longest path 3, capacity sum 804). -/
def dagStructureStmt : Prop :=
  Fintype.card Vertex = 21 ∧
  Fintype.card Edge = 41 ∧
  (∀ e : Edge, vertexLayer (edgeSrc e) < vertexLayer (edgeDst e)) ∧
  (∀ u v k, DirPath u v k → k ≤ 3) ∧
  (∃ u v, DirPath u v 3) ∧
  (∑ e : Edge, edgeCap e = 804) ∧
  (F_lin bVec = 168) ∧
  (bnCap .A + bnCap .B + 2 * bnCap .U + bnCap .V + 3 * bnCap .W = 167)

/-- Individual rate bounds, deterministic coin-fixing reduction, and `VanishingErrorRegion ⊆ BoxB`. -/
def individualRateBoundsStmt : Prop :=
  (∀ (n : ℕ) (code : NetworkCode n), avgError code < 1 →
    ∀ s : Source,
      (1 - avgError code) * (@Fintype.card (code.M s) (code.instFinM s) : ℝ) ≤
        (2 : ℝ) ^ (n * srcCap s)) ∧
  (∀ (n : ℕ) (rcode : RandomizedNetworkCode n),
    ∃ ω : rcode.Coin, avgError (rcode.codeOf ω) ≤ randAvgError rcode) ∧
  (∀ (n : ℕ) (rcode : RandomizedNetworkCode n),
    randAvgError rcode = 0 →
      ∃ ω : rcode.Coin, IsZeroError (rcode.codeOf ω)) ∧
  VanishingErrorRegion ⊆ BoxB

/-- Lemma 2: exact finite-block zero-error counting converse and outer polytope bound. -/
def lemCountingConverseStmt : Prop :=
  (∀ (n : ℕ) (code : NetworkCode n), IsZeroError code →
    (@Fintype.card (code.M .C) (code.instFinM .C)) ^ 2 *
    (@Fintype.card (code.M .X) (code.instFinM .X)) ^ 2 *
    (@Fintype.card (code.M .Y) (code.instFinM .Y)) ^ 2 *
    (@Fintype.card (code.M .K) (code.instFinM .K)) ^ 3 ≤
      bnImageCard code .A * bnImageCard code .B *
      (bnImageCard code .U) ^ 2 * bnImageCard code .V *
      (bnImageCard code .W) ^ 3) ∧
  (∀ (n : ℕ) (code : NetworkCode n), 0 < n → IsZeroError code →
    F_lin (codeRate n code) ≤ 167) ∧
  ZeroErrorRegion ⊆ ZeroErrorPolytope

/-- Lemma 3: existence of binary syndrome matrix with failure probability at most `2^(-n/27)`. -/
def lemSyndromeExistenceStmt : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ H : SyndromeMatrix n,
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)

/-- Section 4: `F_8` field code achievability at the corner and full box `VanishingErrorRegion = BoxB`. -/
def vanishingAchievabilityStmt : Prop :=
  (∀ n : ℕ, 0 < n →
    ∃ code : NetworkCode n,
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s)) ∧
      (∀ msg : ∀ s, code.M s, ∀ t : Sink, t ≠ .T → evalSink code t msg = trueDemand msg t) ∧
      avgError code ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) ∧
  BoxB ⊆ {r | IsSupportedVanishingError r} ∧
  VanishingErrorRegion = BoxB

/-- Section 5: four binary linear boundary codes and exact `ZeroErrorRegion = ZeroErrorPolytope`. -/
def boundaryCodesStmt : Prop :=
  (∃ codeC : NetworkCode 2, IsZeroError codeC ∧
    @Fintype.card (codeC.M .C) (codeC.instFinM .C) = 2 ^ 47 ∧
    @Fintype.card (codeC.M .X) (codeC.instFinM .X) = 2 ^ 24 ∧
    @Fintype.card (codeC.M .Y) (codeC.instFinM .Y) = 2 ^ 24 ∧
    @Fintype.card (codeC.M .K) (codeC.instFinM .K) = 2 ^ 48) ∧
  (∃ codeX : NetworkCode 2, IsZeroError codeX ∧
    @Fintype.card (codeX.M .C) (codeX.instFinM .C) = 2 ^ 48 ∧
    @Fintype.card (codeX.M .X) (codeX.instFinM .X) = 2 ^ 23 ∧
    @Fintype.card (codeX.M .Y) (codeX.instFinM .Y) = 2 ^ 24 ∧
    @Fintype.card (codeX.M .K) (codeX.instFinM .K) = 2 ^ 48) ∧
  (∃ codeY : NetworkCode 2, IsZeroError codeY ∧
    @Fintype.card (codeY.M .C) (codeY.instFinM .C) = 2 ^ 48 ∧
    @Fintype.card (codeY.M .X) (codeY.instFinM .X) = 2 ^ 24 ∧
    @Fintype.card (codeY.M .Y) (codeY.instFinM .Y) = 2 ^ 23 ∧
    @Fintype.card (codeY.M .K) (codeY.instFinM .K) = 2 ^ 48) ∧
  (∃ codeK : NetworkCode 3, IsZeroError codeK ∧
    @Fintype.card (codeK.M .C) (codeK.instFinM .C) = 2 ^ 72 ∧
    @Fintype.card (codeK.M .X) (codeK.instFinM .X) = 2 ^ 36 ∧
    @Fintype.card (codeK.M .Y) (codeK.instFinM .Y) = 2 ^ 36 ∧
    @Fintype.card (codeK.M .K) (codeK.instFinM .K) = 2 ^ 71) ∧
  ZeroErrorPolytope ⊆ {r | IsSupportedZeroError r} ∧
  ZeroErrorRegion = ZeroErrorPolytope

/-- Theorem 1: exact separation of closed zero-error and vanishing-error capacity regions on `G`. -/
def thmMainStmt : Prop :=
  Fintype.card Vertex = 21 ∧
  Fintype.card Edge = 41 ∧
  (∀ u v k, DirPath u v k → k ≤ 3) ∧
  (∃ u v, DirPath u v 3) ∧
  VanishingErrorRegion = BoxB ∧
  ZeroErrorRegion = ZeroErrorPolytope ∧
  bVec ∈ VanishingErrorRegion ∧
  bVec ∉ ZeroErrorRegion ∧
  ZeroErrorRegion ≠ VanishingErrorRegion ∧
  (∀ lam : ℝ, (lam • bVec) ∈ VanishingErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 1) ∧
  (∀ lam : ℝ, (lam • bVec) ∈ ZeroErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 167 / 168) ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' VanishingErrorRegion) 72 ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' ZeroErrorRegion) (215 / 3)

/-- Section 5: 72-message equal-rate reduction and 825-vertex / 1608-edge unit-capacity subdivision. -/
def equalRateAndUnitEdgeStmt : Prop :=
  Fintype.card EqualRateIdx = 72 ∧
  IsGreatest EqualRateVanRegion 1 ∧
  IsGreatest EqualRateZeroRegion (167 / 168) ∧
  Fintype.card UnitVertex = 825 ∧
  Fintype.card UnitEdge = 1608 ∧
  UnitVanishingErrorRegion = VanishingErrorRegion ∧
  UnitZeroErrorRegion = ZeroErrorRegion

/-- Corollary 4: zero-error edge-removal discontinuity (9-bit & 5-bit coverings, sum capacity 215/3 vs 72, `1/9` gap) and vanishing-error continuity. -/
def corEdgeRemovalStmt : Prop :=
  Fintype.card AugVertex = 23 ∧
  Fintype.card AugEdge = 45 ∧
  Fintype.card DelEdge = 44 ∧
  (∀ e : AugEdge, augVertexLayer (augEdgeSrc e) < augVertexLayer (augEdgeDst e)) ∧
  (∀ u v k, AugDirPath u v k → k ≤ 5) ∧
  (∃ u v, AugDirPath u v 5) ∧
  (∀ u v k, DelDirPath u v k → k ≤ 4) ∧
  (∃ u v, DelDirPath u v 4) ∧
  DelZeroErrorRegion = ZeroErrorPolytope ∧
  AugZeroErrorRegion 0 = ZeroErrorPolytope ∧
  bVec ∉ DelZeroErrorRegion ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' DelZeroErrorRegion) (215 / 3) ∧
  (∀ δ : ℝ, 0 < δ → IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' AugZeroErrorRegion δ) 72) ∧
  (∀ (δ : ℝ) (n : ℕ), 0 < n → 9 ≤ δ * ((n + 1 : ℕ) : ℝ) →
    ∃ code : AugNetworkCode δ (n + 1),
      IsAugZeroError code ∧
      @Fintype.card (code.Alp .g_r) (code.instFinAlp .g_r) = 512 ∧
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s))) ∧
  (∀ (δ : ℝ) (n : ℕ), 0 < n → 5 ≤ δ * ((n + 1 : ℕ) : ℝ) →
    ∃ code : AugNetworkCode δ (n + 1),
      IsAugZeroError code ∧
      @Fintype.card (code.Alp .g_r) (code.instFinAlp .g_r) = 32 ∧
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s))) ∧
  (∀ δ : ℝ, 0 < δ → bVec ∈ AugZeroErrorRegion δ) ∧
  DelVanishingErrorRegion = BoxB ∧
  AugVanishingErrorRegion 0 = BoxB ∧
  (∀ δ : ℝ, 0 ≤ δ → BoxB ⊆ AugVanishingErrorRegion δ) ∧
  (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ,
    (∀ s : Source, 0 ≤ r s) ∧ r .C ≤ 24 ∧ r .X ≤ 12 ∧ r .Y ≤ 12 + δ ∧ r .K ≤ 24 ∧ r .X + r .Y ≤ 24) ∧
  (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ,
    ∃ r' ∈ DelVanishingErrorRegion, ∀ s : Source, |r s - r' s| ≤ δ) ∧
  (∀ r ∈ DelZeroErrorRegion, ∃ s : Source, (1 / 9 : ℝ) ≤ |bVec s - r s|) ∧
  (∃ r ∈ DelZeroErrorRegion, ∀ s : Source, |bVec s - r s| = 1 / 9)

/-- Section 4 obstruction controls: quadratic-fiber rectangle-area excess (120 vs 64) and strict positivity of syndrome failure probability. -/
def obstructionControlsStmt : Prop :=
  (∀ de : GF8 × GF8,
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 1)).card = 8 ∧
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 2)).card = 28 ∧
    (∑ ab : GF8 × GF8, (quadFiberLineSlice de ab).card ^ 2) = 120 ∧
    ((quadFiber de).image (fun q => lineObsLeft q.1.1 q.1.2 q.2.1)).card *
      ((quadFiber de).image (fun q => lineObsRight q.1.1 q.1.2 q.2.2)).card = 64) ∧
  (∀ n : ℕ, 0 < n → ∀ H : SyndromeMatrix n,
    0 < syndromeFailFrac H)

/-- Conjunction of all 10 manuscript gates. -/
def VerifiedBundleStmt : Prop :=
  dagStructureStmt ∧
  individualRateBoundsStmt ∧
  lemCountingConverseStmt ∧
  lemSyndromeExistenceStmt ∧
  vanishingAchievabilityStmt ∧
  boundaryCodesStmt ∧
  thmMainStmt ∧
  equalRateAndUnitEdgeStmt ∧
  corEdgeRemovalStmt ∧
  obstructionControlsStmt

end DirectedCoding.Network.SpecGate
