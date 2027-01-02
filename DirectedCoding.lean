module
public import DirectedCoding.Entropy
public import DirectedCoding.Refinements
public import DirectedCoding.Additivity
public import DirectedCoding.Finite

@[expose] public section
namespace DirectedCoding
open DirectedCoding.Network DirectedCoding.Network.SpecDefs DirectedCoding.Network.SpecGate
open DirectedCoding.Network.VanishingCode DirectedCoding.Network.HelperEdge
open Entropy

/-- A fixed matrix is chosen before any of the four independent messages.
This statement includes all six pointwise exact demands and the joint error. -/
def fieldStmt : Prop :=
  ∀ n : ℕ, 0 < n → ∃ H : SyndromeMatrix n,
    syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) ∧
    let d := fieldVanishingCode H
    (∀ s, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s)) ∧
    (∀ m : ∀ s, d.M s, ∀ t, t ≠ Sink.T → evalSink d t m = trueDemand m t) ∧
    avgError d ≤ syndromeFailFrac H ∧ ¬ IsZeroError d

theorem full_corner : fieldStmt := by
  intro n hn
  obtain ⟨H,h⟩ := lemSyndromeExistence_proof n hn
  refine ⟨H,h,card_fieldMsgType n,fieldVanishingCode_six_exact H,
    fieldVanishingCode_avgError_le H,?_⟩
  intro hz
  obtain ⟨a,b,ne,_,_,e⟩ := slope_collision n hn H 0
  have x := ZeroErrorConverse.zeroError_sink _ (hze := hz) .T (zeroPoints a 0)
  have y := ZeroErrorConverse.zeroError_sink _ (hze := hz) .T (zeroPoints b 0)
  have eq := x.symm.trans (e.trans y)
  exact ne (congrArg (fun z : (VecGF8 n × VecGF8 n) × VecGF8 n × VecGF8 n => z.1.1) eq)

def entropyStmt : Prop :=
  ∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
    2 * (sourceBits d .C + sourceBits d .X + sourceBits d .Y) + 3 * sourceBits d .K ≤
      H d .A + H d .B + 2 * H d .U + H d .V + 3 * H d .W

def manuscript : Prop :=
  VerifiedBundleStmt ∧ jointStmt ∧ policies ∧ fieldStmt ∧ entropyStmt ∧
  DelZeroErrorRegion = ZeroErrorRegion ∧ DelVanishingErrorRegion = VanishingErrorRegion

theorem all_results : manuscript :=
  ⟨gate_VerifiedBundleStmt, joint_result, matrix_policies, full_corner,
   fun _ d => entropy_converse d,
   delZeroErrorRegion_eq.trans BinaryCodes.zeroErrorRegion_eq_polytope.symm,
   delVanishingErrorRegion_eq.trans vanishingErrorRegion_eq_boxB.symm⟩

theorem jointStmt_rfl : jointStmt =
  (JointZeroRegion = EqualRateZeroRegion ∧ JointVanRegion = EqualRateVanRegion ∧
  IsGreatest JointVanRegion 1 ∧ IsGreatest JointZeroRegion (167 / 168)) := rfl

theorem policies_rfl : policies =
  ((∀ n : ℕ, 0 < n → ∃ (H : SyndromeMatrix n) (T : Fin 512 → VecGF8 n),
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) ∧
      indexed n (Fin 512) 9 T (fun _ => H)) ∧
  (∀ n : ℕ, ∃ F : GF8 × Fin 3 → SyndromeMatrix n,
      indexed n (Fin 32) 5 (fun j => shiftConst (fin32ToPair j).1) (fun j => F (fin32ToPair j)))) := rfl

theorem fieldStmt_rfl : fieldStmt =
  (∀ n : ℕ, 0 < n → ∃ H : SyndromeMatrix n,
    syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) ∧
    let d := fieldVanishingCode H
    (∀ s, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s)) ∧
    (∀ m : ∀ s, d.M s, ∀ t, t ≠ Sink.T → evalSink d t m = trueDemand m t) ∧
    avgError d ≤ syndromeFailFrac H ∧ ¬ IsZeroError d) := rfl

theorem entropyStmt_rfl : entropyStmt =
  (∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
    2 * (sourceBits d .C + sourceBits d .X + sourceBits d .Y) + 3 * sourceBits d .K ≤
      H d .A + H d .B + 2 * H d .U + H d .V + 3 * H d .W) := rfl

theorem manuscript_rfl : manuscript =
  (VerifiedBundleStmt ∧ jointStmt ∧ policies ∧ fieldStmt ∧ entropyStmt ∧
  DelZeroErrorRegion = ZeroErrorRegion ∧ DelVanishingErrorRegion = VanishingErrorRegion) := rfl

end DirectedCoding
