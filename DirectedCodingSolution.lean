module
public import DirectedCoding

@[expose] public section
namespace DirectedCoding
open Network.SpecDefs

/-- Theorem 1. Closed regions, corner, ray and sum optima on the directed graph. -/
theorem separation : Nonempty (Vertex ≃ Fin 21) ∧ Nonempty (Edge ≃ Fin 41) ∧ (∀ u v k, DirPath u v k → k ≤ 3) ∧ (∃ u v, DirPath u v 3) ∧
  VanishingErrorRegion = BoxB ∧ ZeroErrorRegion = ZeroErrorPolytope ∧ bVec ∈ VanishingErrorRegion ∧ bVec ∉ ZeroErrorRegion ∧ ZeroErrorRegion ≠ VanishingErrorRegion ∧
  (∀ lam : ℝ, (lam • bVec) ∈ VanishingErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 1) ∧ (∀ lam : ℝ, (lam • bVec) ∈ ZeroErrorRegion ↔ 0 ≤ lam ∧ lam ≤ ((167 : ℕ) : ℝ) / ((168 : ℕ) : ℝ)) ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' VanishingErrorRegion) ((72 : ℕ) : ℝ) ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' ZeroErrorRegion) (((215 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
  have h := Network.gate_thmMainStmt
  unfold Network.SpecGate.thmMainStmt at h
  obtain ⟨hv, he, rest⟩ := h
  simp only [Nat.cast_ofNat]
  exact ⟨Fintype.card_eq.mp (hv.trans (Fintype.card_fin 21).symm),
    Fintype.card_eq.mp (he.trans (Fintype.card_fin 41).symm), rest⟩

/-- Lemma 2. Count actual images of all five words for any exact code. -/
theorem counting_converse : (∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
  (@Fintype.card (d.M .C) (d.instFinM .C)) ^ 2 * (@Fintype.card (d.M .X) (d.instFinM .X)) ^ 2 *
  (@Fintype.card (d.M .Y) (d.instFinM .Y)) ^ 2 * (@Fintype.card (d.M .K) (d.instFinM .K)) ^ 3 ≤
  bnImageCard d .A * bnImageCard d .B * (bnImageCard d .U) ^ 2 * bnImageCard d .V * (bnImageCard d .W) ^ 3) ∧
  (∀ (n : ℕ) (d : NetworkCode n), 0 < n → IsZeroError d → F_lin (codeRate n d) ≤ ((167 : ℕ) : ℝ)) ∧ ZeroErrorRegion ⊆ ZeroErrorPolytope := by
  have h := Network.gate_lemCountingConverseStmt
  unfold Network.SpecGate.lemCountingConverseStmt at h
  simpa only [Nat.cast_ofNat] using h

/-- Lemma 3. One binary matrix for each positive length, before the messages. -/
theorem syndrome_existence : ∀ n : ℕ, 0 < n → ∃ H : SyndromeMatrix n, syndromeFailFrac H ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℝ) / ((27 : ℕ) : ℝ)) := by
  have h := Network.gate_lemSyndromeExistenceStmt
  unfold Network.SpecGate.lemSyndromeExistenceStmt at h
  simpa only [Nat.cast_ofNat] using h

/-- Section 4. Exact message sizes, six pointwise decoders and joint error. -/
theorem corner_codes : (∀ n : ℕ, 0 < n → ∃ d : NetworkCode n, (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s)) ∧
  (∀ m : ∀ s, d.M s, ∀ t : Sink, t ≠ .T → evalSink d t m = trueDemand m t) ∧
  avgError d ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℝ) / ((27 : ℕ) : ℝ))) ∧ BoxB ⊆ {r | IsSupportedVanishingError r} ∧ VanishingErrorRegion = BoxB := by
  have h := Network.gate_vanishingAchievabilityStmt
  unfold Network.SpecGate.vanishingAchievabilityStmt at h
  simpa only [Nat.cast_ofNat] using h

/-- Section 5. The four rows give exact codes and support the full polytope. -/
theorem face_codes :
  let row (n a b c k : ℕ) : Prop := (∃ d : NetworkCode n, IsZeroError d ∧
    @Fintype.card (d.M .C) (d.instFinM .C) = 2 ^ a ∧ @Fintype.card (d.M .X) (d.instFinM .X) = 2 ^ b ∧
    @Fintype.card (d.M .Y) (d.instFinM .Y) = 2 ^ c ∧ @Fintype.card (d.M .K) (d.instFinM .K) = 2 ^ k);
  row 2 47 24 24 48 ∧ row 2 48 23 24 48 ∧ row 2 48 24 23 48 ∧ row 3 72 36 36 71 ∧
  ZeroErrorPolytope ⊆ {r | IsSupportedZeroError r} ∧ ZeroErrorRegion = ZeroErrorPolytope := Network.gate_boundaryCodesStmt

/-- Corollary 4. Deleted and augmented regions, both bit budgets and the sharp gap. -/
theorem edge_removal : Nonempty (AugVertex ≃ Fin 23) ∧ Nonempty (AugEdge ≃ Fin 45) ∧ Nonempty (DelEdge ≃ Fin 44) ∧
  (∀ e : AugEdge, augVertexLayer (augEdgeSrc e) < augVertexLayer (augEdgeDst e)) ∧
  (∀ u v k, AugDirPath u v k → k ≤ 5) ∧ (∃ u v, AugDirPath u v 5) ∧ (∀ u v k, DelDirPath u v k → k ≤ 4) ∧ (∃ u v, DelDirPath u v 4) ∧
  DelZeroErrorRegion = ZeroErrorPolytope ∧ AugZeroErrorRegion 0 = ZeroErrorPolytope ∧ bVec ∉ DelZeroErrorRegion ∧
  IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' DelZeroErrorRegion) (((215 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ∧
  (∀ δ : ℝ, 0 < δ → IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' AugZeroErrorRegion δ) ((72 : ℕ) : ℝ)) ∧
  (∀ (δ : ℝ) (n : ℕ), 0 < n → ((9 : ℕ) : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) → ∃ d : AugNetworkCode δ (n + 1),
  IsAugZeroError d ∧ @Fintype.card (d.Alp .g_r) (d.instFinAlp .g_r) = 512 ∧ (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s))) ∧
  (∀ (δ : ℝ) (n : ℕ), 0 < n → ((5 : ℕ) : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) → ∃ d : AugNetworkCode δ (n + 1),
  IsAugZeroError d ∧ @Fintype.card (d.Alp .g_r) (d.instFinAlp .g_r) = 32 ∧ (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s))) ∧
  (∀ δ : ℝ, 0 < δ → bVec ∈ AugZeroErrorRegion δ) ∧ DelVanishingErrorRegion = BoxB ∧ AugVanishingErrorRegion 0 = BoxB ∧
  (∀ δ : ℝ, 0 ≤ δ → BoxB ⊆ AugVanishingErrorRegion δ) ∧
  (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ, (∀ s : Source, 0 ≤ r s) ∧ r .C ≤ ((24 : ℕ) : ℝ) ∧ r .X ≤ ((12 : ℕ) : ℝ) ∧ r .Y ≤ ((12 : ℕ) : ℝ) + δ ∧ r .K ≤ ((24 : ℕ) : ℝ) ∧ r .X + r .Y ≤ ((24 : ℕ) : ℝ)) ∧
  (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ, ∃ r' ∈ DelVanishingErrorRegion, ∀ s : Source, |r s - r' s| ≤ δ) ∧
  (∀ r ∈ DelZeroErrorRegion, ∃ s : Source, (1 / ((9 : ℕ) : ℝ) : ℝ) ≤ |bVec s - r s|) ∧ (∃ r ∈ DelZeroErrorRegion, ∀ s : Source, |bVec s - r s| = 1 / ((9 : ℕ) : ℝ)) := by
  have h := Network.gate_corEdgeRemovalStmt
  unfold Network.SpecGate.corEdgeRemovalStmt at h
  obtain ⟨hv, ha, hd, rest⟩ := h
  simp only [Nat.cast_ofNat]
  exact ⟨Fintype.card_eq.mp (hv.trans (Fintype.card_fin 23).symm),
    Fintype.card_eq.mp (ha.trans (Fintype.card_fin 45).symm),
    Fintype.card_eq.mp (hd.trans (Fintype.card_fin 44).symm), rest⟩

/-- Section 6. Cover differences with 512 shifts of the input or 24 indexed matrices. -/
theorem matrix_covers : ∀ n : ℕ, (0 < n → ∀ H : SyndromeMatrix n, syndromeFailFrac H ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℝ) / ((27 : ℕ) : ℝ)) →
    ∃ T : Fin 512 → Fin (4 * n) → GF8, ∀ z : Fin (4 * n) → GF8, ∃ j : Fin 512, syndromeGoodOn H (zeroSet (z + T j))) ∧
  (∃ F : GF8 × Fin 3 → SyndromeMatrix n, ∀ z : Fin (4 * n) → GF8, ∃ j : GF8 × Fin 3, syndromeGoodOn (F j) (zeroSet (z + (fun _ : Fin (4 * n) => j.1)))) := by
  intro n
  simp only [Nat.cast_ofNat]
  exact ⟨fun hn H h => Network.HelperEdge.exists_shift_cover (Fin 512) (by norm_num) hn H h,
    Network.HelperEdge.exists_24_matrix_cover (n := n)⟩

/-- Appendix A. Shannon entropy in bits under the uniform product law. -/
theorem entropy_converse : ∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
  ((2 : ℕ) : ℝ) * (Entropy.sourceBits d .C + Entropy.sourceBits d .X + Entropy.sourceBits d .Y) + ((3 : ℕ) : ℝ) * Entropy.sourceBits d .K ≤
  Entropy.H d .A + Entropy.H d .B + ((2 : ℕ) : ℝ) * Entropy.H d .U + Entropy.H d .V + ((3 : ℕ) : ℝ) * Entropy.H d .W := fun _ d => Entropy.entropy_converse d

end DirectedCoding
