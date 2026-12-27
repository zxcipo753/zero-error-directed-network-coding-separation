import L275
import Lean
open Lean Meta
run_meta do
  let env ← getEnv
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ZeroErrorNetCoding93).isPrefixOf m || (`L275).isPrefixOf m then
      for c in d.constants do
        let tag := match c with
        | .defnInfo _ => "def"
        | .thmInfo _ => "thm"
        | .inductInfo _ => "types"
        | .recInfo _ => "recs"
        | .ctorInfo _ => "ctors"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .quotInfo _ => "quot"
        if c.isUnsafe || c.isPartial || c.isAxiom || tag == "opaque" then
          throwError "forbidden declaration {c.name}"
        let deps ← Lean.collectAxioms c.name
        for a in deps do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected axiom {a} in {c.name}"
        if tag == "thm" && (c.value? true).isNone then
          throwError "missing proof {c.name}"
        if let some v := c.value? true then
          if v.hasSorry || c.type.hasSorry || v.hasMVar || c.type.hasMVar || v.hasFVar || c.type.hasFVar || v.hasLooseBVars || c.type.hasLooseBVars then
            throwError "term audit failed {c.name}"
        let ax := deps.toList.map Name.toString |>.mergeSort (· < ·)
        IO.println s!"DECL {m} {tag} {isPrivateName c.name} {c.name} {String.intercalate "," ax}"

#print axioms ZeroErrorNetCoding93.gate_dagStructureStmt
#print axioms ZeroErrorNetCoding93.gate_individualRateBoundsStmt
#print axioms ZeroErrorNetCoding93.gate_lemCountingConverseStmt
#print axioms ZeroErrorNetCoding93.gate_lemSyndromeExistenceStmt
#print axioms ZeroErrorNetCoding93.gate_vanishingAchievabilityStmt
#print axioms ZeroErrorNetCoding93.gate_boundaryCodesStmt
#print axioms ZeroErrorNetCoding93.gate_thmMainStmt
#print axioms ZeroErrorNetCoding93.gate_equalRateAndUnitEdgeStmt
#print axioms ZeroErrorNetCoding93.gate_corEdgeRemovalStmt
#print axioms ZeroErrorNetCoding93.gate_obstructionControlsStmt
#print axioms ZeroErrorNetCoding93.dagStructureStmt_rfl
#print axioms ZeroErrorNetCoding93.individualRateBoundsStmt_rfl
#print axioms ZeroErrorNetCoding93.lemCountingConverseStmt_rfl
#print axioms ZeroErrorNetCoding93.lemSyndromeExistenceStmt_rfl
#print axioms ZeroErrorNetCoding93.vanishingAchievabilityStmt_rfl
#print axioms ZeroErrorNetCoding93.boundaryCodesStmt_rfl
#print axioms ZeroErrorNetCoding93.thmMainStmt_rfl
#print axioms ZeroErrorNetCoding93.equalRateAndUnitEdgeStmt_rfl
#print axioms ZeroErrorNetCoding93.corEdgeRemovalStmt_rfl
#print axioms ZeroErrorNetCoding93.obstructionControlsStmt_rfl
#print axioms ZeroErrorNetCoding93.VerifiedBundleStmt_rfl
#print axioms ZeroErrorNetCoding93.verified_bundle
#print axioms ZeroErrorNetCoding93.gate_VerifiedBundleStmt
#print axioms L275.full_corner
#print axioms L275.all_results
#print axioms L275.jointStmt_rfl
#print axioms L275.policies_rfl
#print axioms L275.fieldStmt_rfl
#print axioms L275.entropyStmt_rfl
#print axioms L275.manuscript_rfl
#print axioms L275.joint_zero
#print axioms L275.joint_van
#print axioms L275.joint_maxima
#print axioms L275.joint_result
#print axioms L275.fixed_matrix
#print axioms L275.selected_matrix
#print axioms L275.matrix_policies
#print axioms L275.individual_all
#print axioms L275.tape_fix
#print axioms L275.error_equivalence
#print axioms L275.error_bounds
#print axioms L275.slope_collision
#print axioms L275.Entropy.entropy_converse
#print axioms L275.Entropy.log_counting_via_entropy
#print axioms L275.Entropy.image_bound
#print axioms L275.Entropy.resample
#print axioms L275.Entropy.separate
#print axioms L275.Binary.word0A_add
#print axioms L275.Binary.word0B_add
#print axioms L275.Binary.word0U_add
#print axioms L275.Binary.word0V_add
#print axioms L275.Binary.word0W_add
#print axioms L275.Binary.word1A_add
#print axioms L275.Binary.word1B_add
#print axioms L275.Binary.word1U_add
#print axioms L275.Binary.word1V_add
#print axioms L275.Binary.word1W_add
#print axioms ZeroErrorNetCoding93.MainTheorem.thmMain_proof
#print axioms ZeroErrorNetCoding93.ZeroErrorConverse.lem_counting_converse
#print axioms ZeroErrorNetCoding93.VanishingCode.lemSyndromeExistence_proof
#print axioms ZeroErrorNetCoding93.VanishingCode.corner_vanishing_code_exists
#print axioms ZeroErrorNetCoding93.VanishingCode.fieldVanishingCode_avgError_le
#print axioms ZeroErrorNetCoding93.VanishingCode.fieldVanishingCode_six_exact
#print axioms ZeroErrorNetCoding93.VanishingCode.exists_subset_restriction
#print axioms ZeroErrorNetCoding93.BinaryCodes.boundaryCodes_proof
#print axioms ZeroErrorNetCoding93.HelperEdge.corEdgeRemoval_proof
#print axioms ZeroErrorNetCoding93.HelperEdge.augIndexedFieldCode_isZeroError
#print axioms ZeroErrorNetCoding93.HelperEdge.exists_shift_cover
#print axioms ZeroErrorNetCoding93.HelperEdge.exists_24_matrix_cover
#print axioms ZeroErrorNetCoding93.EqualRateUnitEdge.equalRateAndUnitEdge_proof
