module

public import DirectedCoding.Network.GraphModel
public import DirectedCoding.Network.GF8Field
public import DirectedCoding.Network.ZeroErrorConverse
public import DirectedCoding.Network.VanishingCode
public import DirectedCoding.Network.BinaryCodes
public import DirectedCoding.Network.EqualRateUnitEdge
public import DirectedCoding.Network.HelperEdge

@[expose] public section

namespace DirectedCoding.Network.MainTheorem

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel
open DirectedCoding.Network.GF8Field
open DirectedCoding.Network.ZeroErrorConverse
open DirectedCoding.Network.VanishingCode
open DirectedCoding.Network.BinaryCodes
open DirectedCoding.Network.EqualRateUnitEdge
open DirectedCoding.Network.HelperEdge

/-!
# Theorem 1 and Complete End-to-End Verification Bundle (`VerifiedBundleStmt`)

Combines all modules into `thmMain_proof : thmMainStmt` and
`verified_bundle : VerifiedBundleStmt`.
-/

lemma bVec_mem_vanishing : bVec ∈ VanishingErrorRegion := by
  rw [vanishingErrorRegion_eq_boxB]
  intro s
  cases s <;> dsimp [bVec, srcCap] <;> norm_num

lemma bVec_not_mem_zero : bVec ∉ ZeroErrorRegion := by
  rw [zeroErrorRegion_eq_polytope]
  intro h
  have hF : F_lin bVec ≤ 167 := h.2
  rw [F_lin_bVec] at hF
  norm_num at hF

lemma regions_ne : ZeroErrorRegion ≠ VanishingErrorRegion := by
  intro heq
  exact bVec_not_mem_zero (heq ▸ bVec_mem_vanishing)

lemma ray_mem_vanishing (lam : ℝ) : (lam • bVec) ∈ VanishingErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 1 := by
  rw [vanishingErrorRegion_eq_boxB]
  constructor
  · intro h
    have hC := h .C
    simp only [Pi.smul_apply, smul_eq_mul, bVec, srcCap] at hC
    norm_num at hC
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ s
    simp only [Pi.smul_apply, smul_eq_mul, bVec]
    cases s <;> dsimp [srcCap] <;> norm_num <;> constructor <;> linarith

lemma ray_mem_zero (lam : ℝ) : (lam • bVec) ∈ ZeroErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 167 / 168 := by
  rw [zeroErrorRegion_eq_polytope]
  have hF_eq : F_lin (lam • bVec) = 168 * lam := by
    unfold F_lin bVec
    rw [sum_source]
    simp [fWeight, srcCap]
    ring
  constructor
  · rintro ⟨hBox, hF⟩
    have hC := (hBox .C).1
    simp only [Pi.smul_apply, smul_eq_mul, bVec, srcCap] at hC
    norm_num at hC
    have hF' : F_lin (lam • bVec) ≤ 167 := hF
    rw [hF_eq] at hF'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · intro s
      simp only [Pi.smul_apply, smul_eq_mul, bVec]
      cases s <;> dsimp [srcCap] <;> norm_num <;> constructor <;> linarith
    · change F_lin (lam • bVec) ≤ ((167 : ℕ) : ℝ)
      rw [Nat.cast_ofNat, hF_eq]; linarith

lemma isGreatest_sum_vanishing :
    IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' VanishingErrorRegion) 72 := by
  refine ⟨⟨bVec, bVec_mem_vanishing, by dsimp only; rw [sum_source]; simp [bVec, srcCap]; norm_num⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rw [vanishingErrorRegion_eq_boxB] at hr
  dsimp only; rw [sum_source]
  have hC := (hr .C).2; have hX := (hr .X).2; have hY := (hr .Y).2; have hK := (hr .K).2
  dsimp only [bVec, srcCap] at hC hX hY hK
  norm_num at hC hX hY hK
  linarith

lemma isGreatest_sum_zero :
    IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' ZeroErrorRegion) (215 / 3) := by
  rw [zeroErrorRegion_eq_polytope, ← delZeroErrorRegion_eq]
  exact isGreatest_sum_delZero

theorem thmMain_proof : thmMainStmt :=
  ⟨card_vertex, card_edge, fun _ _ _ h => dirPath_le_three h, exists_dirPath_three,
   vanishingErrorRegion_eq_boxB, zeroErrorRegion_eq_polytope,
   bVec_mem_vanishing, bVec_not_mem_zero, regions_ne,
   ray_mem_vanishing, ray_mem_zero,
   isGreatest_sum_vanishing, isGreatest_sum_zero⟩

end DirectedCoding.Network.MainTheorem

namespace DirectedCoding.Network

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate

theorem gate_dagStructureStmt : SpecGate.dagStructureStmt :=
  GraphModel.dagStructure_proof

theorem gate_individualRateBoundsStmt : SpecGate.individualRateBoundsStmt :=
  GraphModel.individualRateBounds_proof

theorem gate_lemCountingConverseStmt : SpecGate.lemCountingConverseStmt :=
  ZeroErrorConverse.lemCountingConverse_proof

theorem gate_lemSyndromeExistenceStmt : SpecGate.lemSyndromeExistenceStmt :=
  VanishingCode.lemSyndromeExistence_proof

theorem gate_vanishingAchievabilityStmt : SpecGate.vanishingAchievabilityStmt :=
  VanishingCode.vanishingAchievability_proof

theorem gate_boundaryCodesStmt : SpecGate.boundaryCodesStmt :=
  BinaryCodes.boundaryCodes_proof

theorem gate_thmMainStmt : SpecGate.thmMainStmt :=
  MainTheorem.thmMain_proof

theorem gate_equalRateAndUnitEdgeStmt : SpecGate.equalRateAndUnitEdgeStmt :=
  EqualRateUnitEdge.equalRateAndUnitEdge_proof

theorem gate_corEdgeRemovalStmt : SpecGate.corEdgeRemovalStmt :=
  HelperEdge.corEdgeRemoval_proof

theorem gate_obstructionControlsStmt : SpecGate.obstructionControlsStmt :=
  VanishingCode.obstructionControls_proof

theorem dagStructureStmt_rfl : SpecGate.dagStructureStmt =
  (Fintype.card Vertex = 21 ∧
  Fintype.card Edge = 41 ∧
  (∀ e : Edge, vertexLayer (edgeSrc e) < vertexLayer (edgeDst e)) ∧
  (∀ u v k, DirPath u v k → k ≤ 3) ∧
  (∃ u v, DirPath u v 3) ∧
  (∑ e : Edge, edgeCap e = 804) ∧
  (F_lin bVec = 168) ∧
  (bnCap .A + bnCap .B + 2 * bnCap .U + bnCap .V + 3 * bnCap .W = 167)) := rfl

theorem individualRateBoundsStmt_rfl : SpecGate.individualRateBoundsStmt =
  ((∀ (n : ℕ) (code : NetworkCode n), avgError code < 1 →
    ∀ s : Source,
      (1 - avgError code) * (@Fintype.card (code.M s) (code.instFinM s) : ℝ) ≤
        (2 : ℝ) ^ (n * srcCap s)) ∧
  (∀ (n : ℕ) (rcode : RandomizedNetworkCode n),
    ∃ ω : rcode.Coin, avgError (rcode.codeOf ω) ≤ randAvgError rcode) ∧
  (∀ (n : ℕ) (rcode : RandomizedNetworkCode n),
    randAvgError rcode = 0 →
      ∃ ω : rcode.Coin, IsZeroError (rcode.codeOf ω)) ∧
  VanishingErrorRegion ⊆ BoxB) := rfl

theorem lemCountingConverseStmt_rfl : SpecGate.lemCountingConverseStmt =
  ((∀ (n : ℕ) (code : NetworkCode n), IsZeroError code →
    (@Fintype.card (code.M .C) (code.instFinM .C)) ^ 2 *
    (@Fintype.card (code.M .X) (code.instFinM .X)) ^ 2 *
    (@Fintype.card (code.M .Y) (code.instFinM .Y)) ^ 2 *
    (@Fintype.card (code.M .K) (code.instFinM .K)) ^ 3 ≤
      bnImageCard code .A * bnImageCard code .B *
      (bnImageCard code .U) ^ 2 * bnImageCard code .V *
      (bnImageCard code .W) ^ 3) ∧
  (∀ (n : ℕ) (code : NetworkCode n), 0 < n → IsZeroError code →
    F_lin (codeRate n code) ≤ 167) ∧
  ZeroErrorRegion ⊆ ZeroErrorPolytope) := rfl

theorem lemSyndromeExistenceStmt_rfl : SpecGate.lemSyndromeExistenceStmt =
  (∀ n : ℕ, 0 < n →
    ∃ H : SyndromeMatrix n,
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) := rfl

theorem vanishingAchievabilityStmt_rfl : SpecGate.vanishingAchievabilityStmt =
  ((∀ n : ℕ, 0 < n →
    ∃ code : NetworkCode n,
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s)) ∧
      (∀ msg : ∀ s, code.M s, ∀ t : Sink, t ≠ .T → evalSink code t msg = trueDemand msg t) ∧
      avgError code ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) ∧
  BoxB ⊆ {r | IsSupportedVanishingError r} ∧
  VanishingErrorRegion = BoxB) := rfl

theorem boundaryCodesStmt_rfl : SpecGate.boundaryCodesStmt =
  ((∃ codeC : NetworkCode 2, IsZeroError codeC ∧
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
  ZeroErrorRegion = ZeroErrorPolytope) := rfl

theorem thmMainStmt_rfl : SpecGate.thmMainStmt =
  (Fintype.card Vertex = 21 ∧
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
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' ZeroErrorRegion) (215 / 3)) := rfl

theorem equalRateAndUnitEdgeStmt_rfl : SpecGate.equalRateAndUnitEdgeStmt =
  (Fintype.card EqualRateIdx = 72 ∧
  IsGreatest EqualRateVanRegion 1 ∧
  IsGreatest EqualRateZeroRegion (167 / 168) ∧
  Fintype.card UnitVertex = 825 ∧
  Fintype.card UnitEdge = 1608 ∧
  UnitVanishingErrorRegion = VanishingErrorRegion ∧
  UnitZeroErrorRegion = ZeroErrorRegion) := rfl

theorem corEdgeRemovalStmt_rfl : SpecGate.corEdgeRemovalStmt =
  (Fintype.card AugVertex = 23 ∧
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
  (∃ r ∈ DelZeroErrorRegion, ∀ s : Source, |bVec s - r s| = 1 / 9)) := rfl

theorem obstructionControlsStmt_rfl : SpecGate.obstructionControlsStmt =
  ((∀ de : GF8 × GF8,
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 1)).card = 8 ∧
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 2)).card = 28 ∧
    (∑ ab : GF8 × GF8, (quadFiberLineSlice de ab).card ^ 2) = 120 ∧
    ((quadFiber de).image (fun q => lineObsLeft q.1.1 q.1.2 q.2.1)).card *
      ((quadFiber de).image (fun q => lineObsRight q.1.1 q.1.2 q.2.2)).card = 64) ∧
  (∀ n : ℕ, 0 < n → ∀ H : SyndromeMatrix n,
    0 < syndromeFailFrac H)) := rfl

theorem VerifiedBundleStmt_rfl : SpecGate.VerifiedBundleStmt =
  (dagStructureStmt ∧
  individualRateBoundsStmt ∧
  lemCountingConverseStmt ∧
  lemSyndromeExistenceStmt ∧
  vanishingAchievabilityStmt ∧
  boundaryCodesStmt ∧
  thmMainStmt ∧
  equalRateAndUnitEdgeStmt ∧
  corEdgeRemovalStmt ∧
  obstructionControlsStmt) := rfl

theorem verified_bundle :
  SpecGate.dagStructureStmt ∧
  SpecGate.individualRateBoundsStmt ∧
  SpecGate.lemCountingConverseStmt ∧
  SpecGate.lemSyndromeExistenceStmt ∧
  SpecGate.vanishingAchievabilityStmt ∧
  SpecGate.boundaryCodesStmt ∧
  SpecGate.thmMainStmt ∧
  SpecGate.equalRateAndUnitEdgeStmt ∧
  SpecGate.corEdgeRemovalStmt ∧
  SpecGate.obstructionControlsStmt :=
  ⟨gate_dagStructureStmt,
   gate_individualRateBoundsStmt,
   gate_lemCountingConverseStmt,
   gate_lemSyndromeExistenceStmt,
   gate_vanishingAchievabilityStmt,
   gate_boundaryCodesStmt,
   gate_thmMainStmt,
   gate_equalRateAndUnitEdgeStmt,
   gate_corEdgeRemovalStmt,
   gate_obstructionControlsStmt⟩

theorem gate_VerifiedBundleStmt : SpecGate.VerifiedBundleStmt :=
  verified_bundle

end DirectedCoding.Network
