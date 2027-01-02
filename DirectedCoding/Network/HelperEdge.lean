module

public import DirectedCoding.Network.GraphModel
public import DirectedCoding.Network.GF8Field
public import DirectedCoding.Network.ZeroErrorConverse
public import DirectedCoding.Network.VanishingCode
public import DirectedCoding.Network.BinaryCodes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DirectedCoding.Network.HelperEdge

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel
open DirectedCoding.Network.GF8Field
open DirectedCoding.Network.ZeroErrorConverse
open DirectedCoding.Network.VanishingCode
open DirectedCoding.Network.BinaryCodes

/-!
# Section 6: Zero-Error Edge-Removal Discontinuity and Vanishing-Error Continuity (Corollary 4)

Formalizes every claim of Corollary 4 in `main.tex`:
1. Combinatorial DAG counts and longest-path lengths of `G_δ` (23 vertices, 45 edges, depth 5)
   and `G_0` (23 vertices, 44 edges, depth 4).
2. Exact deletion equivalence: `DelZeroErrorRegion = AugZeroErrorRegion 0 = ZeroErrorPolytope`,
   `DelVanishingErrorRegion = AugVanishingErrorRegion 0 = BoxB`, and `bVec ∉ DelZeroErrorRegion`.
3. Nine-bit fixed-matrix covering (`card (Alp .g_r) = 512`) and five-bit matrix-selection covering
   (`card (Alp .g_r) = 32`) restoring `bVec ∈ AugZeroErrorRegion δ` for all `δ > 0`.
4. Individual and joint upper bounds on `AugVanishingErrorRegion δ` (`r_C ≤ 24`, `r_X ≤ 12`,
   `r_Y ≤ 12 + δ`, `r_K ≤ 24`, `r_X + r_Y ≤ 24`), yielding:
   - zero-error sum capacity `215 / 3` at deletion and `72` for all `δ > 0`,
   - continuity of `AugVanishingErrorRegion δ` at deletion (`ℓ_∞` Hausdorff distance `≤ δ`),
   - exact `ℓ_∞` zero-error discontinuity gap `1 / 9` at deletion.
-/

/-! ## Part 1: Augmented and Deleted DAG Structure -/

lemma card_augVertex : Fintype.card AugVertex = 23 := by
  rw [Fintype.card_congr AugVertex.equivSum]
  simp [Fintype.card_sum, card_source, card_bottleneck, card_sink]

lemma card_delEdge : Fintype.card DelEdge = 44 := by
  rw [Fintype.card_congr DelEdge.equivSum]
  simp [Fintype.card_sum, card_edge]

lemma card_augEdge : Fintype.card AugEdge = 45 := by
  rw [Fintype.card_congr AugEdge.equivSum]
  simp [Fintype.card_sum, card_delEdge]

lemma augEdge_layer_lt (e : AugEdge) : augVertexLayer (augEdgeSrc e) < augVertexLayer (augEdgeDst e) := by
  cases e with
  | g_r => decide
  | ofDel d =>
      cases d with
      | old e' => cases e' <;> decide
      | sX_r | sX_g | sY_g => decide

lemma augVertexLayer_le_five (v : AugVertex) : augVertexLayer v ≤ 5 := by
  cases v <;> simp [augVertexLayer]

lemma augDirPath_layer_add {u v : AugVertex} {k : ℕ} (h : AugDirPath u v k) :
    augVertexLayer u + k ≤ augVertexLayer v := by
  induction h with
  | nil _ => simp
  | cons e hs hd _ ih =>
      have hlt := augEdge_layer_lt e
      subst hs; subst hd
      omega

lemma augDirPath_le_five {u v : AugVertex} {k : ℕ} (h : AugDirPath u v k) : k ≤ 5 := by
  have h1 := augDirPath_layer_add h
  have h2 := augVertexLayer_le_five v
  omega

lemma exists_augDirPath_five : ∃ u v, AugDirPath u v 5 :=
  ⟨.src .X, .sink .T,
    .cons (.ofDel .sX_g) rfl rfl
      (.cons .g_r rfl rfl
        (.cons (.ofDel (.old .sX_pA)) rfl rfl
          (.cons (.ofDel (.old .bnA)) rfl rfl
            (.cons (.ofDel (.old .qA_T)) rfl rfl (.nil _)))))⟩

def delVertexLayer : AugVertex → ℕ
  | .src _ => 0
  | .gNode => 1
  | .rNode => 1
  | .pNode _ => 2
  | .qNode _ => 3
  | .sink _ => 4

lemma delEdge_layer_lt (e : DelEdge) : delVertexLayer (delEdgeSrc e) < delVertexLayer (delEdgeDst e) := by
  cases e with
  | old e' => cases e' <;> decide
  | sX_r | sX_g | sY_g => decide

lemma delVertexLayer_le_four (v : AugVertex) : delVertexLayer v ≤ 4 := by
  cases v <;> simp [delVertexLayer]

lemma delDirPath_layer_add {u v : AugVertex} {k : ℕ} (h : DelDirPath u v k) :
    delVertexLayer u + k ≤ delVertexLayer v := by
  induction h with
  | nil _ => simp
  | cons e hs hd _ ih =>
      have hlt := delEdge_layer_lt e
      subst hs; subst hd
      omega

lemma delDirPath_le_four {u v : AugVertex} {k : ℕ} (h : DelDirPath u v k) : k ≤ 4 := by
  have h1 := delDirPath_layer_add h
  have h2 := delVertexLayer_le_four v
  omega

lemma exists_delDirPath_four : ∃ u v, DelDirPath u v 4 :=
  ⟨.src .X, .sink .T,
    .cons .sX_r rfl rfl
      (.cons (.old .sX_pA) rfl rfl
        (.cons (.old .bnA) rfl rfl
          (.cons (.old .qA_T) rfl rfl (.nil _))))⟩

/-! ## Part 2: Deletion Equivalence (`DelNetworkCode` ↔ `NetworkCode`, `AugNetworkCode 0` ↔ `DelNetworkCode`) -/

def delInToBaseIn {n : ℕ} (code : DelNetworkCode n) :
    ∀ v : Vertex, VertexInput code.M (fun e => code.Alp (.old e)) v →
      DelVertexInput code.M code.Alp (rerouteVertexSrc v)
  | .src .C, c => c
  | .src .Y, y => y
  | .src .K, k => k
  | .src .X, x => fun ⟨e, he⟩ =>
      match e, he with
      | .sX_r, _ => code.enc .sX_r x
  | .pNode _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .old e', h' => inp ⟨e', by cases e' <;> cases h' <;> rfl⟩
  | .qNode _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .old e', h' => inp ⟨e', by cases e' <;> cases h' <;> rfl⟩
  | .sink _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .old e', h' => inp ⟨e', by cases e' <;> cases h' <;> rfl⟩

def delToBase {n : ℕ} (code : DelNetworkCode n) : NetworkCode n where
  M := code.M
  instFinM := code.instFinM
  instNeM := code.instNeM
  Alp := fun e => code.Alp (.old e)
  instFinAlp := fun e => code.instFinAlp (.old e)
  cap_ok := fun e => code.cap_ok (.old e)
  enc := fun e inp => code.enc (.old e) (delInToBaseIn code (edgeSrc e) inp)
  dec := fun t inp => code.dec t (fun ⟨e, he⟩ =>
    match e, he with
    | .old e', h' => inp ⟨e', by cases e' <;> cases h' <;> rfl⟩)

lemma evalBn_delToBase {n : ℕ} (code : DelNetworkCode n) (msg : ∀ s, code.M s) (E : Bottleneck) :
    evalBn (delToBase code) msg E = evalDelBn code msg E := by
  cases E <;>
  · dsimp only [evalBn, delToBase, delInToBaseIn, evalDelBn, edgeSrc]
    congr 1; funext ⟨e, he⟩; cases e with
    | old e' => cases e' <;> cases he <;> rfl
    | sX_r | sX_g | sY_g => cases he

lemma evalEdge_delToBase {n : ℕ} (code : DelNetworkCode n) (msg : ∀ s, code.M s) (e : Edge) :
    evalEdge (delToBase code) msg e = evalDelEdge code msg (.old e) := by
  cases e
  case bnA => exact evalBn_delToBase code msg .A
  case bnB => exact evalBn_delToBase code msg .B
  case bnU => exact evalBn_delToBase code msg .U
  case bnV => exact evalBn_delToBase code msg .V
  case bnW => exact evalBn_delToBase code msg .W
  case qA_T | qA_LA =>
    dsimp only [evalEdge, delToBase, delInToBaseIn, evalDelEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' with
    | old e'' => cases e'' <;> cases he'; exact evalBn_delToBase code msg .A
    | sX_r | sX_g | sY_g => cases he'
  case qB_T | qB_LB =>
    dsimp only [evalEdge, delToBase, delInToBaseIn, evalDelEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' with
    | old e'' => cases e'' <;> cases he'; exact evalBn_delToBase code msg .B
    | sX_r | sX_g | sY_g => cases he'
  case qU_LA | qU_LB =>
    dsimp only [evalEdge, delToBase, delInToBaseIn, evalDelEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' with
    | old e'' => cases e'' <;> cases he'; exact evalBn_delToBase code msg .U
    | sX_r | sX_g | sY_g => cases he'
  case qV_LC =>
    dsimp only [evalEdge, delToBase, delInToBaseIn, evalDelEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' with
    | old e'' => cases e'' <;> cases he'; exact evalBn_delToBase code msg .V
    | sX_r | sX_g | sY_g => cases he'
  case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
    dsimp only [evalEdge, delToBase, delInToBaseIn, evalDelEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' with
    | old e'' => cases e'' <;> cases he'; exact evalBn_delToBase code msg .W
    | sX_r | sX_g | sY_g => cases he'
  all_goals rfl

lemma evalSink_delToBase {n : ℕ} (code : DelNetworkCode n) (t : Sink) (msg : ∀ s, code.M s) :
    evalSink (delToBase code) t msg = evalDelSink code t msg := by
  dsimp only [evalSink, delToBase, evalDelSink]
  congr 1; funext ⟨e, he⟩
  cases e with
  | old e' => exact evalEdge_delToBase code msg e'
  | sX_r | sX_g | sY_g => cases he

lemma isZeroError_delToBase {n : ℕ} (code : DelNetworkCode n) (hze : IsDelZeroError code) :
    IsZeroError (delToBase code) := by
  intro msg ⟨t, ht⟩
  exact ht ((evalSink_delToBase code t msg).trans (hze msg t))

lemma avgError_delToBase {n : ℕ} (code : DelNetworkCode n) :
    avgError (delToBase code) = delAvgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  have hiff : ∀ msg : ∀ s, code.M s, codeError (delToBase code) msg ↔ delCodeError code msg := by
    intro msg; unfold codeError delCodeError; simp_rw [evalSink_delToBase]; rfl
  unfold avgError delAvgError
  have hcard :
      (@Finset.filter (∀ s, code.M s) (fun msg => codeError (delToBase code) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, code.M s) (delCodeError code)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => hiff msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

/-! ### Reverse Embedding: `NetworkCode n → DelNetworkCode n` (when `|M X| ≤ 2^(12n)`) -/

abbrev baseDelAlp {n : ℕ} (code : NetworkCode n) : DelEdge → Type
  | .old e => code.Alp e
  | .sX_r => code.M .X
  | .sX_g => Unit
  | .sY_g => Unit

abbrev baseDelAlpFin {n : ℕ} (code : NetworkCode n) : (e : DelEdge) → Fintype (baseDelAlp code e)
  | .old e => code.instFinAlp e
  | .sX_r => code.instFinM .X
  | .sX_g => inferInstance
  | .sY_g => inferInstance

def baseInFromDelIn {n : ℕ} (code : NetworkCode n) :
    ∀ v : Vertex, DelVertexInput code.M (baseDelAlp code) (rerouteVertexSrc v) →
      VertexInput code.M code.Alp v
  | .src .C, c => c
  | .src .Y, y => y
  | .src .K, k => k
  | .src .X, inp => inp ⟨.sX_r, rfl⟩
  | .pNode _, inp => fun ⟨e, he⟩ => inp ⟨.old e, by simp [delEdgeDst, liftVertexDst, rerouteVertexSrc, he]⟩
  | .qNode _, inp => fun ⟨e, he⟩ => inp ⟨.old e, by simp [delEdgeDst, liftVertexDst, rerouteVertexSrc, he]⟩
  | .sink _, inp => fun ⟨e, he⟩ => inp ⟨.old e, by simp [delEdgeDst, liftVertexDst, rerouteVertexSrc, he]⟩

def baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12)) : DelNetworkCode n where
  M := code.M
  instFinM := code.instFinM
  instNeM := code.instNeM
  Alp := baseDelAlp code
  instFinAlp := baseDelAlpFin code
  cap_ok := fun e => by
    cases e with
    | old e' => exact code.cap_ok e'
    | sX_r => exact hX
    | sX_g | sY_g =>
        change Fintype.card Unit ≤ 2 ^ (n * 12)
        rw [Fintype.card_unit]
        exact Nat.one_le_pow _ _ (by norm_num)
  enc := fun e inp =>
    match e with
    | .old e' => code.enc e' (baseInFromDelIn code (edgeSrc e') inp)
    | .sX_r => inp
    | .sX_g => ()
    | .sY_g => ()
  dec := fun t inp => code.dec t (baseInFromDelIn code (.sink t) inp)

lemma evalDelBn_baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12))
    (msg : ∀ s, code.M s) (E : Bottleneck) :
    evalDelBn (baseToDel code hX) msg E = evalBn code msg E := by
  cases E <;>
  · dsimp only [evalDelBn, baseToDel, baseInFromDelIn, evalBn, edgeSrc]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he <;> rfl

lemma evalDelEdge_baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12))
    (msg : ∀ s, code.M s) (e : Edge) :
    evalDelEdge (baseToDel code hX) msg (.old e) = evalEdge code msg e := by
  cases e
  case bnA => exact evalDelBn_baseToDel code hX msg .A
  case bnB => exact evalDelBn_baseToDel code hX msg .B
  case bnU => exact evalDelBn_baseToDel code hX msg .U
  case bnV => exact evalDelBn_baseToDel code hX msg .V
  case bnW => exact evalDelBn_baseToDel code hX msg .W
  case qA_T | qA_LA =>
    dsimp only [evalDelEdge, baseToDel, baseInFromDelIn, evalEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact evalDelBn_baseToDel code hX msg .A
  case qB_T | qB_LB =>
    dsimp only [evalDelEdge, baseToDel, baseInFromDelIn, evalEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact evalDelBn_baseToDel code hX msg .B
  case qU_LA | qU_LB =>
    dsimp only [evalDelEdge, baseToDel, baseInFromDelIn, evalEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact evalDelBn_baseToDel code hX msg .U
  case qV_LC =>
    dsimp only [evalDelEdge, baseToDel, baseInFromDelIn, evalEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact evalDelBn_baseToDel code hX msg .V
  case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
    dsimp only [evalDelEdge, baseToDel, baseInFromDelIn, evalEdge, edgeSrc]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact evalDelBn_baseToDel code hX msg .W
  all_goals rfl

lemma evalDelSink_baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12))
    (t : Sink) (msg : ∀ s, code.M s) :
    evalDelSink (baseToDel code hX) t msg = evalSink code t msg := by
  dsimp only [evalDelSink, baseToDel, baseInFromDelIn, evalSink]
  congr 1; funext ⟨e, he⟩
  exact evalDelEdge_baseToDel code hX msg e

lemma isDelZeroError_baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12))
    (hze : IsZeroError code) : IsDelZeroError (baseToDel code hX) := by
  intro msg t
  have h1 : evalDelSink (baseToDel code hX) t msg = evalSink code t msg :=
    evalDelSink_baseToDel code hX t msg
  rw [h1]
  by_contra hne
  exact hze msg ⟨t, hne⟩

lemma delAvgError_baseToDel {n : ℕ} (code : NetworkCode n)
    (hX : @Fintype.card (code.M .X) (code.instFinM .X) ≤ 2 ^ (n * 12)) :
    delAvgError (baseToDel code hX) = avgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  have hiff : ∀ msg : ∀ s, code.M s, delCodeError (baseToDel code hX) msg ↔ codeError code msg := by
    intro msg; unfold delCodeError codeError; simp_rw [evalDelSink_baseToDel]; rfl
  unfold delAvgError avgError
  have hcard :
      (@Finset.filter (∀ s, code.M s) (fun msg => delCodeError (baseToDel code hX) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, code.M s) (codeError code)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => hiff msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

/-! ### `DelNetworkCode n` ↔ `AugNetworkCode δ n` (at `δ ≥ 0` and `δ = 0`) -/

abbrev delToAugAlp {n : ℕ} (code : DelNetworkCode n) : AugEdge → Type
  | .ofDel e => code.Alp e
  | .g_r => Unit

abbrev delToAugAlpFin {n : ℕ} (code : DelNetworkCode n) : (e : AugEdge) → Fintype (delToAugAlp code e)
  | .ofDel e => code.instFinAlp e
  | .g_r => inferInstance

def delInFromAugIn {n : ℕ} (code : DelNetworkCode n) :
    ∀ v : AugVertex, AugVertexInput code.M (delToAugAlp code) v →
      DelVertexInput code.M code.Alp v
  | .src _, m => m
  | .gNode, inp => fun ⟨e, he⟩ => inp ⟨.ofDel e, by simp [augEdgeDst, he]⟩
  | .rNode, inp => fun ⟨e, he⟩ => inp ⟨.ofDel e, by simp [augEdgeDst, he]⟩
  | .pNode _, inp => fun ⟨e, he⟩ => inp ⟨.ofDel e, by simp [augEdgeDst, he]⟩
  | .qNode _, inp => fun ⟨e, he⟩ => inp ⟨.ofDel e, by simp [augEdgeDst, he]⟩
  | .sink _, inp => fun ⟨e, he⟩ => inp ⟨.ofDel e, by simp [augEdgeDst, he]⟩

def delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n) : AugNetworkCode δ n where
  M := code.M
  instFinM := code.instFinM
  instNeM := code.instNeM
  Alp := delToAugAlp code
  instFinAlp := delToAugAlpFin code
  cap_del_ok := fun e => code.cap_ok e
  cap_helper_ok := by
    change (Fintype.card Unit : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (δ * (n : ℝ))
    rw [Nat.cast_ofNat, Fintype.card_unit, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hδ (Nat.cast_nonneg n))
  enc := fun e inp =>
    match e with
    | .ofDel d => code.enc d (delInFromAugIn code (delEdgeSrc d) inp)
    | .g_r => ()
  dec := fun t inp => code.dec t (delInFromAugIn code (.sink t) inp)

lemma delInFromAugIn_rNode_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n)
    (msg : ∀ s, code.M s) :
    delInFromAugIn code .rNode (evalAugRIn (delToAug δ hδ code) msg) =
      fun ⟨e', he'⟩ =>
        match e', he' with
        | .sX_r, _ => code.enc .sX_r (msg .X) := by
  funext ⟨e', he'⟩
  cases e' with
  | sX_r => rfl
  | sX_g | sY_g => cases he'
  | old e'' => cases e'' <;> cases he'

lemma evalAugBn_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n)
    (msg : ∀ s, code.M s) (E : Bottleneck) :
    evalAugBn (delToAug δ hδ code) msg E = evalDelBn code msg E := by
  have hr := delInFromAugIn_rNode_delToAug δ hδ code msg
  cases E <;>
  · refine congrArg (code.enc (.old _)) ?_
    funext ⟨e, he⟩
    cases e with
    | sX_r | sX_g | sY_g => cases he
    | old e' =>
        cases e' <;> cases he
        all_goals first | rfl | exact congrArg (code.enc (.old _)) hr

lemma evalAugEdge_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n)
    (msg : ∀ s, code.M s) (d : DelEdge) :
    evalAugEdge (delToAug δ hδ code) msg (.ofDel d) = evalDelEdge code msg d := by
  have hr := delInFromAugIn_rNode_delToAug δ hδ code msg
  cases d with
  | sX_r | sX_g | sY_g => rfl
  | old e =>
      cases e
      case bnA => exact evalAugBn_delToAug δ hδ code msg .A
      case bnB => exact evalAugBn_delToAug δ hδ code msg .B
      case bnU => exact evalAugBn_delToAug δ hδ code msg .U
      case bnV => exact evalAugBn_delToAug δ hδ code msg .V
      case bnW => exact evalAugBn_delToAug δ hδ code msg .W
      case sX_pA | sX_pU | sX_pV | sX_pW | sX_TY | sX_TC =>
        exact congrArg (code.enc (.old _)) hr
      case qA_T | qA_LA =>
        dsimp only [evalAugEdge, delToAug, delInFromAugIn, evalDelEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | old e'' => cases e'' <;> cases he'; exact evalAugBn_delToAug δ hδ code msg .A
        | sX_r | sX_g | sY_g => cases he'
      case qB_T | qB_LB =>
        dsimp only [evalAugEdge, delToAug, delInFromAugIn, evalDelEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | old e'' => cases e'' <;> cases he'; exact evalAugBn_delToAug δ hδ code msg .B
        | sX_r | sX_g | sY_g => cases he'
      case qU_LA | qU_LB =>
        dsimp only [evalAugEdge, delToAug, delInFromAugIn, evalDelEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | old e'' => cases e'' <;> cases he'; exact evalAugBn_delToAug δ hδ code msg .U
        | sX_r | sX_g | sY_g => cases he'
      case qV_LC =>
        dsimp only [evalAugEdge, delToAug, delInFromAugIn, evalDelEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | old e'' => cases e'' <;> cases he'; exact evalAugBn_delToAug δ hδ code msg .V
        | sX_r | sX_g | sY_g => cases he'
      case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
        dsimp only [evalAugEdge, delToAug, delInFromAugIn, evalDelEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | old e'' => cases e'' <;> cases he'; exact evalAugBn_delToAug δ hδ code msg .W
        | sX_r | sX_g | sY_g => cases he'
      all_goals rfl

lemma evalAugSink_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n)
    (t : Sink) (msg : ∀ s, code.M s) :
    evalAugSink (delToAug δ hδ code) t msg = evalDelSink code t msg := by
  dsimp only [evalAugSink, delToAug, delInFromAugIn, evalDelSink]
  congr 1; funext ⟨d, hd⟩
  exact evalAugEdge_delToAug δ hδ code msg d

lemma isAugZeroError_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n)
    (hze : IsDelZeroError code) : IsAugZeroError (delToAug δ hδ code) := by
  intro msg t
  exact (evalAugSink_delToAug δ hδ code t msg).trans (hze msg t)

lemma augAvgError_delToAug {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (code : DelNetworkCode n) :
    augAvgError (delToAug δ hδ code) = delAvgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  have hiff : ∀ msg : ∀ s, code.M s, augCodeError (delToAug δ hδ code) msg ↔ delCodeError code msg := by
    intro msg; unfold augCodeError delCodeError; simp_rw [evalAugSink_delToAug]; rfl
  unfold augAvgError delAvgError
  have hcard :
      (@Finset.filter (∀ s, code.M s) (fun msg => augCodeError (delToAug δ hδ code) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, code.M s) (delCodeError code)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => hiff msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

/-! ### Constant Helper Reduction at `δ = 0`: `AugNetworkCode 0 n → DelNetworkCode n` -/

lemma augZero_helper_subsingleton {n : ℕ} (code : AugNetworkCode 0 n) :
    Subsingleton (code.Alp .g_r) := by
  let _ := code.instFinAlp .g_r
  have hleR : (Fintype.card (code.Alp .g_r) : ℝ) ≤ 1 := by
    have h := code.cap_helper_ok
    rw [Nat.cast_ofNat, zero_mul, Real.rpow_zero] at h
    exact h
  have hle : Fintype.card (code.Alp .g_r) ≤ 1 := by exact_mod_cast hleR
  exact Fintype.card_le_one_iff_subsingleton.mp hle

noncomputable def augZeroHelperConst {n : ℕ} (code : AugNetworkCode 0 n) : code.Alp .g_r :=
  evalAugEdge code (fun s => Classical.choice (code.instNeM s)) .g_r

def augInFromDelInConst {n : ℕ} (code : AugNetworkCode 0 n) (g₀ : code.Alp .g_r) :
    ∀ v : AugVertex, DelVertexInput code.M (fun d => code.Alp (.ofDel d)) v →
      AugVertexInput code.M code.Alp v
  | .src _, m => m
  | .gNode, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel d, h' => inp ⟨d, h'⟩
  | .rNode, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel d, h' => inp ⟨d, h'⟩
      | .g_r, _ => g₀
  | .pNode _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel d, h' => inp ⟨d, h'⟩
  | .qNode _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel d, h' => inp ⟨d, h'⟩
  | .sink _, inp => fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel d, h' => inp ⟨d, h'⟩

noncomputable def augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) : DelNetworkCode n where
  M := code.M
  instFinM := code.instFinM
  instNeM := code.instNeM
  Alp := fun d => code.Alp (.ofDel d)
  instFinAlp := fun d => code.instFinAlp (.ofDel d)
  cap_ok := fun d => code.cap_del_ok d
  enc := fun d inp => code.enc (.ofDel d) (augInFromDelInConst code (augZeroHelperConst code) (delEdgeSrc d) inp)
  dec := fun t inp => code.dec t (augInFromDelInConst code (augZeroHelperConst code) (.sink t) inp)

lemma evalAugRIn_eq_const {n : ℕ} (code : AugNetworkCode 0 n) (msg : ∀ s, code.M s) :
    evalAugRIn code msg =
      augInFromDelInConst code (augZeroHelperConst code) .rNode (fun ⟨e', he'⟩ =>
        match e', he' with
        | .sX_r, _ => code.enc (.ofDel .sX_r) (msg .X)) := by
  have _ := augZero_helper_subsingleton code
  funext ⟨e, he⟩
  cases e with
  | g_r => exact Subsingleton.elim _ _
  | ofDel d =>
      cases d with
      | sX_r => rfl
      | sX_g | sY_g => cases he
      | old e' => cases e' <;> cases he

lemma evalDelBn_augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) (msg : ∀ s, code.M s) (E : Bottleneck) :
    evalDelBn (augZeroToDel code) msg E = evalAugBn code msg E := by
  have hr := evalAugRIn_eq_const code msg
  cases E <;>
  · refine congrArg (code.enc (.ofDel (.old _))) ?_
    funext ⟨e, he⟩
    cases e with
    | g_r => cases he
    | ofDel d =>
        cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' =>
            cases e' <;> cases he
            all_goals first | rfl | exact congrArg (code.enc (.ofDel (.old _))) hr.symm

lemma evalDelEdge_augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) (msg : ∀ s, code.M s) (d : DelEdge) :
    evalDelEdge (augZeroToDel code) msg d = evalAugEdge code msg (.ofDel d) := by
  have hr := evalAugRIn_eq_const code msg
  cases d with
  | sX_r | sX_g | sY_g => rfl
  | old e =>
      cases e
      case bnA => exact evalDelBn_augZeroToDel code msg .A
      case bnB => exact evalDelBn_augZeroToDel code msg .B
      case bnU => exact evalDelBn_augZeroToDel code msg .U
      case bnV => exact evalDelBn_augZeroToDel code msg .V
      case bnW => exact evalDelBn_augZeroToDel code msg .W
      case sX_pA | sX_pU | sX_pV | sX_pW | sX_TY | sX_TC =>
        exact congrArg (code.enc (.ofDel (.old _))) hr.symm
      case qA_T | qA_LA =>
        dsimp only [evalDelEdge, augZeroToDel, augInFromDelInConst, evalAugEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | g_r => cases he'
        | ofDel d' => cases d' with
          | old e'' => cases e'' <;> cases he'; exact evalDelBn_augZeroToDel code msg .A
          | sX_r | sX_g | sY_g => cases he'
      case qB_T | qB_LB =>
        dsimp only [evalDelEdge, augZeroToDel, augInFromDelInConst, evalAugEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | g_r => cases he'
        | ofDel d' => cases d' with
          | old e'' => cases e'' <;> cases he'; exact evalDelBn_augZeroToDel code msg .B
          | sX_r | sX_g | sY_g => cases he'
      case qU_LA | qU_LB =>
        dsimp only [evalDelEdge, augZeroToDel, augInFromDelInConst, evalAugEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | g_r => cases he'
        | ofDel d' => cases d' with
          | old e'' => cases e'' <;> cases he'; exact evalDelBn_augZeroToDel code msg .U
          | sX_r | sX_g | sY_g => cases he'
      case qV_LC =>
        dsimp only [evalDelEdge, augZeroToDel, augInFromDelInConst, evalAugEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | g_r => cases he'
        | ofDel d' => cases d' with
          | old e'' => cases e'' <;> cases he'; exact evalDelBn_augZeroToDel code msg .V
          | sX_r | sX_g | sY_g => cases he'
      case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
        dsimp only [evalDelEdge, augZeroToDel, augInFromDelInConst, evalAugEdge, delEdgeSrc]
        congr 1; funext ⟨e', he'⟩; cases e' with
        | g_r => cases he'
        | ofDel d' => cases d' with
          | old e'' => cases e'' <;> cases he'; exact evalDelBn_augZeroToDel code msg .W
          | sX_r | sX_g | sY_g => cases he'
      all_goals rfl

lemma evalDelSink_augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) (t : Sink) (msg : ∀ s, code.M s) :
    evalDelSink (augZeroToDel code) t msg = evalAugSink code t msg := by
  dsimp only [evalDelSink, augZeroToDel, augInFromDelInConst, evalAugSink]
  congr 1; funext ⟨e, he⟩
  cases e with
  | g_r => cases he
  | ofDel d => exact evalDelEdge_augZeroToDel code msg d

lemma isDelZeroError_augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) (hze : IsAugZeroError code) :
    IsDelZeroError (augZeroToDel code) := by
  intro msg t
  exact (evalDelSink_augZeroToDel code t msg).trans (hze msg t)

lemma delAvgError_augZeroToDel {n : ℕ} (code : AugNetworkCode 0 n) :
    delAvgError (augZeroToDel code) = augAvgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  have hiff : ∀ msg : ∀ s, code.M s, delCodeError (augZeroToDel code) msg ↔ augCodeError code msg := by
    intro msg; unfold delCodeError augCodeError; simp_rw [evalDelSink_augZeroToDel]; rfl
  unfold delAvgError augAvgError
  have hcard :
      (@Finset.filter (∀ s, code.M s) (fun msg => delCodeError (augZeroToDel code) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, code.M s) (augCodeError code)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => hiff msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

/-! ### Region Equalities at Deletion -/

theorem delZeroErrorRegion_eq : DelZeroErrorRegion = ZeroErrorPolytope := by
  rw [← zeroErrorRegion_eq_polytope]
  unfold DelZeroErrorRegion ZeroErrorRegion
  congr 1; ext r; constructor
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    exact ⟨hnn, n, hmono, hpos, fun k => delToBase (codes k),
      fun k => isZeroError_delToBase (codes k) (hze k), hrate⟩
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    have hX : ∀ k, @Fintype.card ((codes k).M .X) ((codes k).instFinM .X) ≤ 2 ^ (n k * 12) := by
      intro k
      have h0 : avgError (codes k) = 0 := avgError_eq_zero_of_isZeroError (codes k) (hze k)
      have hbd := individual_rate_bound (n k) (codes k) (by linarith) .X
      rw [h0, sub_zero, one_mul] at hbd
      exact_mod_cast hbd
    exact ⟨hnn, n, hmono, hpos, fun k => baseToDel (codes k) (hX k),
      fun k => isDelZeroError_baseToDel (codes k) (hX k) (hze k), hrate⟩

theorem augZeroErrorRegion_zero_eq : AugZeroErrorRegion 0 = ZeroErrorPolytope := by
  rw [← delZeroErrorRegion_eq]
  unfold AugZeroErrorRegion DelZeroErrorRegion
  congr 1; ext r; constructor
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    exact ⟨hnn, n, hmono, hpos, fun k => augZeroToDel (codes k),
      fun k => isDelZeroError_augZeroToDel (codes k) (hze k), hrate⟩
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    exact ⟨hnn, n, hmono, hpos, fun k => delToAug 0 le_rfl (codes k),
      fun k => isAugZeroError_delToAug 0 le_rfl (codes k) (hze k), hrate⟩

theorem delVanishingErrorRegion_eq : DelVanishingErrorRegion = BoxB := by
  apply le_antisymm
  · rw [← vanishingErrorRegion_eq_boxB]
    apply closure_mono
    rintro r ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
    refine ⟨hnn, n, hmono, hpos, fun k => delToBase (codes k), ?_, hrate⟩
    simpa only [avgError_delToBase] using herr
  · apply subset_trans _ subset_closure
    intro r hr
    refine ⟨fun s => (hr s).1, fun k => k + 1, fun _ _ hab => Nat.add_lt_add_right hab 1,
      fun k => Nat.succ_pos k, ?_⟩
    have hex : ∀ k : ℕ, ∃ code : DelNetworkCode (k + 1),
        delAvgError code ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 27) ∧
        ∀ s : Source, r s - 1 / ((k + 1 : ℕ) : ℝ) ≤ delCodeRate (k + 1) code s := by
      intro k
      set n := k + 1
      have hn : 0 < n := Nat.succ_pos k
      obtain ⟨base, hbase_card, _, hbase_err⟩ := corner_vanishing_code_exists n hn
      let m : Source → ℕ := fun s => 2 ^ ⌊(n : ℝ) * r s⌋₊
      have hm_pos : ∀ s, 1 ≤ m s := fun s => Nat.one_le_pow _ _ (by decide)
      have hm_le : ∀ s, m s ≤ @Fintype.card (base.M s) (base.instFinM s) := by
        intro s
        rw [hbase_card s]
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.floor_le_of_le
        push_cast
        exact mul_le_mul_of_nonneg_left (hr s).2 (Nat.cast_nonneg n)
      obtain ⟨code', hcard', herr'⟩ := exists_subset_restriction base m hm_pos hm_le
      have hXle : @Fintype.card (code'.M .X) (code'.instFinM .X) ≤ 2 ^ (n * 12) := by
        rw [hcard' .X]; simpa [hbase_card .X, srcCap] using hm_le .X
      refine ⟨baseToDel code' hXle, ?_, fun s => ?_⟩
      · rw [delAvgError_baseToDel]; exact le_trans herr' hbase_err
      · unfold delCodeRate
        rw [Nat.cast_ofNat]
        change r s - 1 / (n : ℝ) ≤ Real.logb 2 (@Fintype.card (code'.M s) (code'.instFinM s) : ℝ) / (n : ℝ)
        rw [hcard' s]
        have hlog : (n : ℝ) * r s - 1 ≤ Real.logb 2 (m s : ℝ) := by
          unfold m
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          linarith [Nat.lt_floor_add_one ((n : ℝ) * r s)]
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hnR]
        have : (r s - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * r s - 1 := by field_simp [ne_of_gt hnR]
        linarith
    refine ⟨fun k => (hex k).choose, ?_, ?_⟩
    · have hupper : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 27)) Filter.atTop (nhds 0) := by
        have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 27) := by positivity
        have hlt1 : (2 : ℝ) ^ (-(1 : ℝ) / 27) < 1 := by
          calc (2 : ℝ) ^ (-(1 : ℝ) / 27) < (2 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
            _ = 1 := Real.rpow_zero _
        have hshift := (tendsto_pow_atTop_nhds_zero_of_lt_one hbase hlt1).comp (Filter.tendsto_add_atTop_nat 1)
        refine hshift.congr (fun k => ?_)
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hnn : ∀ k, 0 ≤ delAvgError (hex k).choose := fun k => by
        unfold delAvgError; positivity
      exact squeeze_zero hnn (fun k => (hex k).choose_spec.1) hupper
    · intro s ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ε)
      refine ⟨K₀, fun k hk => ?_⟩
      have hlb := (hex k).choose_spec.2 s
      have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hpos]
        have hkR : (K₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ k + 1)
        have h1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hK₀ hkR
        have h2 := mul_lt_mul_of_pos_left h1 hε
        field_simp [ne_of_gt hε] at h2
        linarith
      linarith

theorem augVanishingErrorRegion_zero_eq : AugVanishingErrorRegion 0 = BoxB := by
  rw [← delVanishingErrorRegion_eq]
  unfold AugVanishingErrorRegion DelVanishingErrorRegion
  congr 1; ext r; constructor
  · rintro ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
    refine ⟨hnn, n, hmono, hpos, fun k => augZeroToDel (codes k), ?_, hrate⟩
    simpa only [delAvgError_augZeroToDel] using herr
  · rintro ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
    refine ⟨hnn, n, hmono, hpos, fun k => delToAug 0 le_rfl (codes k), ?_, hrate⟩
    simpa only [augAvgError_delToAug] using herr

theorem boxB_subset_augVanishing (δ : ℝ) (hδ : 0 ≤ δ) : BoxB ⊆ AugVanishingErrorRegion δ := by
  rw [← delVanishingErrorRegion_eq]
  apply closure_mono
  rintro r ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
  refine ⟨hnn, n, hmono, hpos, fun k => delToAug δ hδ (codes k), ?_, hrate⟩
  simpa only [augAvgError_delToAug] using herr

lemma bVec_not_mem_delZero : bVec ∉ DelZeroErrorRegion := by
  rw [delZeroErrorRegion_eq]
  intro h
  have hF : F_lin bVec ≤ 167 := h.2
  rw [F_lin_bVec] at hF
  norm_num at hF

/-! ## Part 3: Unified Indexed-Helper Field Code (`AugNetworkCode δ (n + 1)`) -/

abbrev augFieldAlp (n : ℕ) (Idx : Type) : AugEdge → Type
  | .g_r => Idx
  | .ofDel .sX_r => VecGF8 n
  | .ofDel .sX_g => VecGF8 n
  | .ofDel .sY_g => VecGF8 n
  | .ofDel (.old .sX_pA) => VecGF8 n × Idx
  | .ofDel (.old .sX_pW) => VecGF8 n × Idx
  | .ofDel (.old .bnA) | .ofDel (.old .qA_T) | .ofDel (.old .qA_LA) =>
      (VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2)) × Idx
  | .ofDel (.old .bnW) | .ofDel (.old .qW_TX) | .ofDel (.old .qW_TY) | .ofDel (.old .qW_TC)
  | .ofDel (.old .qW_LA) | .ofDel (.old .qW_LB) | .ofDel (.old .qW_LC) =>
      (VecGF8 n × VecGF8 n) × Idx
  | .ofDel (.old e) => fieldEdgeAlp n e

abbrev augFieldAlpFin (n : ℕ) (Idx : Type) [Fintype Idx] :
    (e : AugEdge) → Fintype (augFieldAlp n Idx e)
  | .g_r => inferInstance
  | .ofDel .sX_r => inferInstance
  | .ofDel .sX_g => inferInstance
  | .ofDel .sY_g => inferInstance
  | .ofDel (.old .sX_pA) => inferInstance
  | .ofDel (.old .sX_pW) => inferInstance
  | .ofDel (.old .bnA) | .ofDel (.old .qA_T) | .ofDel (.old .qA_LA) => inferInstance
  | .ofDel (.old .bnW) | .ofDel (.old .qW_TX) | .ofDel (.old .qW_TY) | .ofDel (.old .qW_TC)
  | .ofDel (.old .qW_LA) | .ofDel (.old .qW_LB) | .ofDel (.old .qW_LC) => inferInstance
  | .ofDel (.old .sC_pA) | .ofDel (.old .sC_pB) | .ofDel (.old .sC_pU) | .ofDel (.old .sC_pW)
  | .ofDel (.old .sC_TX) | .ofDel (.old .sC_TY) | .ofDel (.old .sC_LC) => inferInstance
  | .ofDel (.old .sX_pU) | .ofDel (.old .sX_pV) | .ofDel (.old .sX_TY) | .ofDel (.old .sX_TC) => inferInstance
  | .ofDel (.old .sY_pB) | .ofDel (.old .sY_pU) | .ofDel (.old .sY_pV) | .ofDel (.old .sY_pW)
  | .ofDel (.old .sY_TX) | .ofDel (.old .sY_TC) => inferInstance
  | .ofDel (.old .sK_pW) | .ofDel (.old .sK_TX) | .ofDel (.old .sK_TY) | .ofDel (.old .sK_TC) => inferInstance
  | .ofDel (.old .bnB) | .ofDel (.old .qB_T) | .ofDel (.old .qB_LB) => inferInstance
  | .ofDel (.old .bnU) | .ofDel (.old .qU_LA) | .ofDel (.old .qU_LB) => inferInstance
  | .ofDel (.old .bnV) | .ofDel (.old .qV_LC) => inferInstance

lemma augFieldAlp_cap_ok (n : ℕ) (Idx : Type) [Fintype Idx]
    (hIdx_le : Fintype.card Idx ≤ 2 ^ 12) (d : DelEdge) :
    @Fintype.card (augFieldAlp n Idx (.ofDel d)) (augFieldAlpFin n Idx (.ofDel d)) ≤
      2 ^ ((n + 1) * delEdgeCap d) := by
  cases d with
  | sX_r | sX_g | sY_g =>
      change Fintype.card (VecGF8 n) ≤ 2 ^ ((n + 1) * 12)
      rw [card_vecGF8]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  | old e =>
      have hstep : ∀ e' : Edge,
          @Fintype.card (fieldEdgeAlp n e') (fieldEdgeFin n e') ≤ 2 ^ ((n + 1) * edgeCap e') :=
        fun e' => le_trans (card_fieldEdgeAlp_le n e')
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ n)))
      cases e with
      | sX_pA | sX_pW =>
          change Fintype.card (VecGF8 n × Idx) ≤ 2 ^ ((n + 1) * 12)
          rw [Fintype.card_prod, card_vecGF8]
          calc 2 ^ (12 * n) * Fintype.card Idx
              ≤ 2 ^ (12 * n) * 2 ^ 12 := Nat.mul_le_mul_left _ hIdx_le
            _ = 2 ^ ((n + 1) * 12) := by rw [← pow_add]; congr 1; ring
      | bnA | qA_T | qA_LA =>
          change Fintype.card ((VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2)) × Idx) ≤
            2 ^ ((n + 1) * 26)
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_vecGF8,
            Fintype.card_fun, ZMod.card, Fintype.card_fin]
          calc 2 ^ (12 * n) * (2 ^ (12 * n) * 2 ^ (2 * n)) * Fintype.card Idx
              ≤ 2 ^ (12 * n) * (2 ^ (12 * n) * 2 ^ (2 * n)) * 2 ^ 12 := Nat.mul_le_mul_left _ hIdx_le
            _ = 2 ^ (26 * n + 12) := by simp only [← pow_add]; congr 1; ring
            _ ≤ 2 ^ ((n + 1) * 26) := Nat.pow_le_pow_right (by norm_num) (by omega)
      | bnW | qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
          change Fintype.card ((VecGF8 n × VecGF8 n) × Idx) ≤ 2 ^ ((n + 1) * 24)
          rw [Fintype.card_prod, Fintype.card_prod, card_vecGF8]
          calc 2 ^ (12 * n) * 2 ^ (12 * n) * Fintype.card Idx
              ≤ 2 ^ (12 * n) * 2 ^ (12 * n) * 2 ^ 12 := Nat.mul_le_mul_left _ hIdx_le
            _ = 2 ^ (24 * n + 12) := by simp only [← pow_add]; congr 1; ring
            _ ≤ 2 ^ ((n + 1) * 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
      | sC_pA => exact hstep .sC_pA
      | sC_pB => exact hstep .sC_pB
      | sY_pB => exact hstep .sY_pB
      | sC_pU => exact hstep .sC_pU
      | sX_pU => exact hstep .sX_pU
      | sY_pU => exact hstep .sY_pU
      | sX_pV => exact hstep .sX_pV
      | sY_pV => exact hstep .sY_pV
      | sC_pW => exact hstep .sC_pW
      | sY_pW => exact hstep .sY_pW
      | sK_pW => exact hstep .sK_pW
      | bnB => exact hstep .bnB
      | bnU => exact hstep .bnU
      | bnV => exact hstep .bnV
      | qB_T => exact hstep .qB_T
      | qU_LA => exact hstep .qU_LA
      | qB_LB => exact hstep .qB_LB
      | qU_LB => exact hstep .qU_LB
      | qV_LC => exact hstep .qV_LC
      | sC_TX => exact hstep .sC_TX
      | sY_TX => exact hstep .sY_TX
      | sK_TX => exact hstep .sK_TX
      | sC_TY => exact hstep .sC_TY
      | sX_TY => exact hstep .sX_TY
      | sK_TY => exact hstep .sK_TY
      | sX_TC => exact hstep .sX_TC
      | sY_TC => exact hstep .sY_TC
      | sK_TC => exact hstep .sK_TC
      | sC_LC => exact hstep .sC_LC

noncomputable def augIndexedFieldCode {δ : ℝ} {n : ℕ} (Idx : Type) [Fintype Idx]
    (hIdx_le : Fintype.card Idx ≤ 2 ^ 12)
    (hIdx_helper : (Fintype.card Idx : ℝ) ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)))
    (shiftOf : Idx → VecGF8 n) (matOf : Idx → SyndromeMatrix n)
    (hcov : ∀ z : VecGF8 n, ∃ j : Idx, syndromeGoodOn (matOf j) (zeroSet (z + shiftOf j))) :
    AugNetworkCode δ (n + 1) where
  M := fieldMsgType n
  instFinM := fieldMsgFin n
  instNeM := fieldMsgNe n
  Alp := augFieldAlp n Idx
  instFinAlp := augFieldAlpFin n Idx
  cap_del_ok := augFieldAlp_cap_ok n Idx hIdx_le
  cap_helper_ok := by simpa only [Nat.cast_ofNat] using hIdx_helper
  enc := fun e inp =>
    match e with
    | .g_r =>
        let x : VecGF8 n := inp ⟨.ofDel .sX_g, rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel .sY_g, rfl⟩
        Classical.choose (hcov (x + y))
    | .ofDel .sX_r => inp
    | .ofDel .sX_g => inp
    | .ofDel .sY_g => inp
    | .ofDel (.old .sC_pA) | .ofDel (.old .sC_pB) | .ofDel (.old .sC_pU) | .ofDel (.old .sC_pW)
    | .ofDel (.old .sC_TX) | .ofDel (.old .sC_TY) | .ofDel (.old .sC_LC) => inp
    | .ofDel (.old .sY_pB) | .ofDel (.old .sY_pU) | .ofDel (.old .sY_pV) | .ofDel (.old .sY_pW)
    | .ofDel (.old .sY_TX) | .ofDel (.old .sY_TC) => inp
    | .ofDel (.old .sK_pW) | .ofDel (.old .sK_TX) | .ofDel (.old .sK_TY) | .ofDel (.old .sK_TC) => inp
    | .ofDel (.old .sX_pA) =>
        let x : VecGF8 n := inp ⟨.ofDel .sX_r, rfl⟩
        let j : Idx := inp ⟨.g_r, rfl⟩
        (x + shiftOf j, j)
    | .ofDel (.old .sX_pW) =>
        let x : VecGF8 n := inp ⟨.ofDel .sX_r, rfl⟩
        let j : Idx := inp ⟨.g_r, rfl⟩
        (x + shiftOf j, j)
    | .ofDel (.old .sX_pU) | .ofDel (.old .sX_pV) | .ofDel (.old .sX_TY) | .ofDel (.old .sX_TC) =>
        let x : VecGF8 n := inp ⟨.ofDel .sX_r, rfl⟩
        let j : Idx := inp ⟨.g_r, rfl⟩
        x + shiftOf j
    | .ofDel (.old .bnA) =>
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_pA), rfl⟩
        let xj : VecGF8 n × Idx := inp ⟨.ofDel (.old .sX_pA), rfl⟩
        ((xj.1, vecMul c.1 xj.1 + c.2, (matOf xj.2).mulVec (Function.uncurry c.1)), xj.2)
    | .ofDel (.old .bnB) =>
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_pB), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_pB), rfl⟩
        (y, vecMul c.1 y + c.2)
    | .ofDel (.old .bnU) =>
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_pU), rfl⟩
        let x' : VecGF8 n := inp ⟨.ofDel (.old .sX_pU), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_pU), rfl⟩
        c.1 + x' + y
    | .ofDel (.old .bnV) =>
        let x' : VecGF8 n := inp ⟨.ofDel (.old .sX_pV), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_pV), rfl⟩
        packPairs x' y
    | .ofDel (.old .bnW) =>
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_pW), rfl⟩
        let xj : VecGF8 n × Idx := inp ⟨.ofDel (.old .sX_pW), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_pW), rfl⟩
        let k : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sK_pW), rfl⟩
        ((k.1 + (c.1 + xj.1 + y), k.2 + (c.2 + vecMul xj.1 y)), xj.2)
    | .ofDel (.old .qA_T) | .ofDel (.old .qA_LA) => inp ⟨.ofDel (.old .bnA), rfl⟩
    | .ofDel (.old .qB_T) | .ofDel (.old .qB_LB) => inp ⟨.ofDel (.old .bnB), rfl⟩
    | .ofDel (.old .qU_LA) | .ofDel (.old .qU_LB) => inp ⟨.ofDel (.old .bnU), rfl⟩
    | .ofDel (.old .qV_LC) => inp ⟨.ofDel (.old .bnV), rfl⟩
    | .ofDel (.old .qW_TX) | .ofDel (.old .qW_TY) | .ofDel (.old .qW_TC)
    | .ofDel (.old .qW_LA) | .ofDel (.old .qW_LB) | .ofDel (.old .qW_LC) => inp ⟨.ofDel (.old .bnW), rfl⟩
  dec := fun t inp =>
    match t with
    | .T =>
        let aj : (VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2)) × Idx := inp ⟨.ofDel (.old .qA_T), rfl⟩
        let b : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .qB_T), rfl⟩
        let res := decodeT_field (matOf aj.2) aj.1 b
        (res.1, res.2.1 + shiftOf aj.2, res.2.2)
    | .T_X =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_TX), rfl⟩
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_TX), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_TX), rfl⟩
        let k : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sK_TX), rfl⟩
        ((wj.1.1 + k.1) + c.1 + y) + shiftOf wj.2
    | .T_Y =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_TY), rfl⟩
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_TY), rfl⟩
        let x' : VecGF8 n := inp ⟨.ofDel (.old .sX_TY), rfl⟩
        let k : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sK_TY), rfl⟩
        (wj.1.1 + k.1) + c.1 + x'
    | .T_C =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_TC), rfl⟩
        let x' : VecGF8 n := inp ⟨.ofDel (.old .sX_TC), rfl⟩
        let y : VecGF8 n := inp ⟨.ofDel (.old .sY_TC), rfl⟩
        let k : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sK_TC), rfl⟩
        ((wj.1.1 + k.1) + x' + y, (wj.1.2 + k.2) + vecMul x' y)
    | .L_A =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_LA), rfl⟩
        let aj : (VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2)) × Idx := inp ⟨.ofDel (.old .qA_LA), rfl⟩
        let d : VecGF8 n := inp ⟨.ofDel (.old .qU_LA), rfl⟩
        let eRec := aj.1.2.1 + vecMul aj.1.1 aj.1.1 + vecMul d aj.1.1
        (wj.1.1 + d, wj.1.2 + eRec)
    | .L_B =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_LB), rfl⟩
        let b : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .qB_LB), rfl⟩
        let d : VecGF8 n := inp ⟨.ofDel (.old .qU_LB), rfl⟩
        let eRec := b.2 + vecMul b.1 b.1 + vecMul d b.1
        (wj.1.1 + d, wj.1.2 + eRec)
    | .L_C =>
        let wj : (VecGF8 n × VecGF8 n) × Idx := inp ⟨.ofDel (.old .qW_LC), rfl⟩
        let v : Fin n → Fin 4 → UnorderedPairGF8 := inp ⟨.ofDel (.old .qV_LC), rfl⟩
        let c : VecGF8 n × VecGF8 n := inp ⟨.ofDel (.old .sC_LC), rfl⟩
        let dRec := c.1 + unpackPairSum v
        let eRec := c.2 + unpackPairMul v
        (wj.1.1 + dRec, wj.1.2 + eRec)

lemma coincidenceSet_eq_zeroSet {n : ℕ} (x y : VecGF8 n) :
    coincidenceSet x y = zeroSet (x + y) := by
  ext i
  simp only [coincidenceSet, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact gf8_eq_iff_add_eq_zero (x i) (y i)

lemma augIndexedFieldCode_isZeroError {δ : ℝ} {n : ℕ} (Idx : Type) [Fintype Idx]
    (hIdx_le : Fintype.card Idx ≤ 2 ^ 12)
    (hIdx_helper : (Fintype.card Idx : ℝ) ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)))
    (shiftOf : Idx → VecGF8 n) (matOf : Idx → SyndromeMatrix n)
    (hcov : ∀ z : VecGF8 n, ∃ j : Idx, syndromeGoodOn (matOf j) (zeroSet (z + shiftOf j))) :
    IsAugZeroError (augIndexedFieldCode Idx hIdx_le hIdx_helper shiftOf matOf hcov) := by
  intro msg t
  let c : VecGF8 n × VecGF8 n := msg .C
  let x : VecGF8 n := msg .X
  let y : VecGF8 n := msg .Y
  let k : VecGF8 n × VecGF8 n := msg .K
  let j : Idx := Classical.choose (hcov (x + y))
  have hj : syndromeGoodOn (matOf j) (zeroSet ((x + y) + shiftOf j)) :=
    Classical.choose_spec (hcov (x + y))
  let x' : VecGF8 n := x + shiftOf j
  have hcoinc : coincidenceSet x' y = zeroSet ((x + y) + shiftOf j) := by
    rw [coincidenceSet_eq_zeroSet]
    congr 1
    funext i; dsimp only [x', Pi.add_apply]; abel
  have hgood : syndromeGoodOn (matOf j) (coincidenceSet x' y) := by
    rwa [hcoinc]
  cases t with
  | T =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change (let res := decodeT_field (matOf j) (x', vecMul c.1 x' + c.2, (matOf j).mulVec (Function.uncurry c.1))
                (y, vecMul c.1 y + c.2)
              (res.1, res.2.1 + shiftOf j, res.2.2)) = (c, x, y)
      rw [decodeT_field_exact (matOf j) c.1 c.2 x' y hgood]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change (x + shiftOf j) + shiftOf j = x
      rw [add_assoc, vecGF8_add_self, add_zero]
  | T_X =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change ((k.1 + (c.1 + x' + y) + k.1) + c.1 + y) + shiftOf j = x
      have hx' : (k.1 + (c.1 + x' + y) + k.1) + c.1 + y = x' := by
        calc (k.1 + (c.1 + x' + y) + k.1) + c.1 + y
            = x' + (k.1 + k.1) + (c.1 + c.1) + (y + y) := by abel
          _ = x' := by simp [vecGF8_add_self]
      rw [hx']
      change (x + shiftOf j) + shiftOf j = x
      rw [add_assoc, vecGF8_add_self, add_zero]
  | T_Y =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change (k.1 + (c.1 + x' + y) + k.1) + c.1 + x' = y
      calc (k.1 + (c.1 + x' + y) + k.1) + c.1 + x'
          = y + (k.1 + k.1) + (c.1 + c.1) + (x' + x') := by abel
        _ = y := by simp [vecGF8_add_self]
  | T_C =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change ((k.1 + (c.1 + x' + y) + k.1) + x' + y,
              (k.2 + (c.2 + vecMul x' y) + k.2) + vecMul x' y) = c
      refine Prod.ext ?_ ?_
      · calc (k.1 + (c.1 + x' + y) + k.1) + x' + y
            = c.1 + (k.1 + k.1) + (x' + x') + (y + y) := by abel
          _ = c.1 := by simp [vecGF8_add_self]
      · calc (k.2 + (c.2 + vecMul x' y) + k.2) + vecMul x' y
            = c.2 + (k.2 + k.2) + (vecMul x' y + vecMul x' y) := by abel
          _ = c.2 := by simp [vecGF8_add_self]
  | L_A =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change (k.1 + (c.1 + x' + y) + (c.1 + x' + y),
              k.2 + (c.2 + vecMul x' y) + ((vecMul c.1 x' + c.2) + vecMul x' x' + vecMul (c.1 + x' + y) x')) = k
      have heRec : (vecMul c.1 x' + c.2) + vecMul x' x' + vecMul (c.1 + x' + y) x' =
          c.2 + vecMul x' y := by
        funext i; dsimp only [Pi.add_apply, vecMul]
        exact gf8_recover_e_from_point (c.1 i + x' i + y i) (c.2 i + gf8Mul (x' i) (y i))
          (x' i) (gf8Mul (c.1 i) (x' i) + c.2 i) (gf8_quad_at_x (c.1 i) (c.2 i) (x' i) (y i))
      rw [heRec]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [add_assoc, vecGF8_add_self, add_zero]
      · dsimp only; rw [add_assoc, vecGF8_add_self, add_zero]
  | L_B =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change (k.1 + (c.1 + x' + y) + (c.1 + x' + y),
              k.2 + (c.2 + vecMul x' y) + ((vecMul c.1 y + c.2) + vecMul y y + vecMul (c.1 + x' + y) y)) = k
      have heRec : (vecMul c.1 y + c.2) + vecMul y y + vecMul (c.1 + x' + y) y =
          c.2 + vecMul x' y := by
        funext i; dsimp only [Pi.add_apply, vecMul]
        exact gf8_recover_e_from_point (c.1 i + x' i + y i) (c.2 i + gf8Mul (x' i) (y i))
          (y i) (gf8Mul (c.1 i) (y i) + c.2 i) (gf8_quad_at_y (c.1 i) (c.2 i) (x' i) (y i))
      rw [heRec]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [add_assoc, vecGF8_add_self, add_zero]
      · dsimp only; rw [add_assoc, vecGF8_add_self, add_zero]
  | L_C =>
      dsimp only [evalAugSink, evalAugEdge, evalAugBn, evalAugRIn, augIndexedFieldCode, trueDemand]
      change (k.1 + (c.1 + x' + y) + (c.1 + unpackPairSum (packPairs x' y)),
              k.2 + (c.2 + vecMul x' y) + (c.2 + unpackPairMul (packPairs x' y))) = k
      rw [unpackPairSum_pack, unpackPairMul_pack]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [← add_assoc c.1 x' y, add_assoc, vecGF8_add_self, add_zero]
      · dsimp only; rw [add_assoc, vecGF8_add_self, add_zero]

/-! ## Part 4: Nine-Bit Fixed-Matrix Covering (`512` Shifts) -/

lemma badZ_frac_eq_syndromeFailFrac {n : ℕ} (H : SyndromeMatrix n)
    [DecidablePred (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))] :
    ((Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))).card : ℝ) /
      (Fintype.card (VecGF8 n) : ℝ) = syndromeFailFrac H := by
  let badZ := Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))
  let _ := Classical.decPred (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
  let badXY := Finset.univ.filter (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
  have hbij : badXY.card = Fintype.card (VecGF8 n) * badZ.card := by
    have hEq : badXY.card = ((Finset.univ : Finset (VecGF8 n)) ×ˢ badZ).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.1 + p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [badXY, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [badZ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
        rwa [← coincidenceSet_eq_zeroSet]
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        apply Prod.ext h1
        rw [h1] at h2
        have := congrArg (p₂.1 + ·) h2
        simpa [← add_assoc, vecGF8_add_self] using this
      · intro q hq
        rcases q with ⟨q1, q2⟩
        simp only [badZ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hq
        refine ⟨(q1, q1 + q2), ?_, ?_⟩
        · simp only [badXY, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [coincidenceSet_eq_zeroSet]
          have : q1 + (q1 + q2) = q2 := by rw [← add_assoc, vecGF8_add_self, zero_add]
          rwa [this]
        · refine Prod.ext rfl ?_
          dsimp only
          rw [← add_assoc, vecGF8_add_self, zero_add]
    rw [hEq, Finset.card_product, Finset.card_univ]
  unfold syndromeFailFrac
  have hpos : (Fintype.card (VecGF8 n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := VecGF8 n)).ne'
  have hbad_eq : ((@Finset.filter _ (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
      (Classical.decPred _) Finset.univ).card : ℝ) = (badXY.card : ℝ) := rfl
  rw [hbad_eq, hbij, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_left _ _ hpos]

lemma exists_shift_cover {n : ℕ} (Idx : Type) [Fintype Idx] (hK : 324 < Fintype.card Idx)
    (hn : 0 < n) (H : SyndromeMatrix n)
    (hH : syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) :
    ∃ T : Idx → VecGF8 n, ∀ z : VecGF8 n, ∃ j : Idx, syndromeGoodOn H (zeroSet (z + T j)) := by
  classical
  let K : ℕ := Fintype.card Idx
  let badZ := Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))
  have hbadZ_frac : (badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) :=
    le_trans (le_of_eq (badZ_frac_eq_syndromeFailFrac H)) hH
  let uncov (T : Idx → VecGF8 n) : ℕ :=
    (Finset.univ.filter (fun z : VecGF8 n => ∀ j : Idx, z + T j ∈ badZ)).card
  have hsum_uncov : ∑ T : Idx → VecGF8 n, uncov T =
      Fintype.card (VecGF8 n) * badZ.card ^ K := by
    simp only [uncov, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ z : VecGF8 n,
        (∑ T : Idx → VecGF8 n, if ∀ j : Idx, z + T j ∈ badZ then 1 else 0) = badZ.card ^ K := by
      intro z
      rw [← Finset.card_filter]
      let S : Finset (VecGF8 n) := badZ.image (fun w => z + w)
      have hS_card : S.card = badZ.card := by
        apply Finset.card_image_of_injective
        intro w₁ w₂ heq
        have := congrArg (z + ·) heq
        simpa [← add_assoc, vecGF8_add_self] using this
      have hset : Finset.univ.filter (fun T : Idx → VecGF8 n => ∀ j : Idx, z + T j ∈ badZ) =
          Fintype.piFinset (fun _ : Idx => S) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, Finset.mem_image]
        constructor
        · intro h j
          exact ⟨z + T j, h j, by rw [← add_assoc, vecGF8_add_self, zero_add]⟩
        · intro h j
          rcases h j with ⟨w, hw, hzw⟩
          rw [← hzw, ← add_assoc, vecGF8_add_self, zero_add]
          exact hw
      rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hS_card]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardT : Fintype.card (Idx → VecGF8 n) = (Fintype.card (VecGF8 n)) ^ K := by
    rw [Fintype.card_fun]
  have hlt_real : ((∑ T : Idx → VecGF8 n, uncov T : ℕ) : ℝ) <
      (Fintype.card (Idx → VecGF8 n) : ℝ) := by
    rw [hsum_uncov, hcardT]
    push_cast
    have hVpos : (0 : ℝ) < (Fintype.card (VecGF8 n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := VecGF8 n)
    have hVK_pos : (0 : ℝ) < (Fintype.card (VecGF8 n) : ℝ) ^ K := pow_pos hVpos K
    rw [← div_lt_one hVK_pos, mul_div_assoc, ← div_pow]
    have hpow_le : ((badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ)) ^ K ≤
        ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K :=
      pow_le_pow_left₀ (by positivity) hbadZ_frac K
    have hV_eq : (Fintype.card (VecGF8 n) : ℝ) = (2 : ℝ) ^ ((12 * n : ℕ) : ℝ) := by
      rw [card_vecGF8, Real.rpow_natCast]; push_cast; rfl
    have hcomb : (Fintype.card (VecGF8 n) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K =
        (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) := by
      have hKpow : ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K =
          (2 : ℝ) ^ ((-(n : ℝ) / 27) * (K : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 27)) K, ← Real.rpow_mul (by norm_num)]
      rw [hV_eq, hKpow, ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hlt1 : (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) < 1 := by
      have hKR : (324 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hneg : (12 - (K : ℝ) / 27) * (n : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hnR
      calc (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
        _ = 1 := Real.rpow_zero _
    calc (Fintype.card (VecGF8 n) : ℝ) * ((badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ)) ^ K
        ≤ (Fintype.card (VecGF8 n) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hVpos)
      _ = (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) := hcomb
      _ < 1 := hlt1
  have hlt_nat : ∑ T : Idx → VecGF8 n, uncov T < Fintype.card (Idx → VecGF8 n) := by
    exact_mod_cast hlt_real
  by_contra hno
  push Not at hno
  have hge1 : ∀ T : Idx → VecGF8 n, 1 ≤ uncov T := by
    intro T
    obtain ⟨z, hz⟩ := hno T
    exact Finset.card_pos.mpr ⟨z, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, badZ]; exact hz⟩
  have hsum_ge : Fintype.card (Idx → VecGF8 n) ≤ ∑ T : Idx → VecGF8 n, uncov T := by
    calc Fintype.card (Idx → VecGF8 n) = ∑ _T : Idx → VecGF8 n, 1 := by simp
      _ ≤ ∑ T : Idx → VecGF8 n, uncov T := Finset.sum_le_sum (fun T _ => hge1 T)
  omega

theorem aug_nine_bit_exists (δ : ℝ) (n : ℕ) (hn : 0 < n) (h9 : 9 ≤ δ * ((n + 1 : ℕ) : ℝ)) :
    ∃ code : AugNetworkCode δ (n + 1),
      IsAugZeroError code ∧
      @Fintype.card (code.Alp .g_r) (code.instFinAlp .g_r) = 512 ∧
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s)) := by
  have hcard512 : Fintype.card (Fin 9 → Bool) = 512 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  obtain ⟨H, hH⟩ := lemSyndromeExistence_proof n hn
  obtain ⟨T, hT⟩ := exists_shift_cover (Fin 9 → Bool) (by omega) hn H hH
  have hhelper : (Fintype.card (Fin 9 → Bool) : ℝ) ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)) := by
    rw [hcard512]
    calc (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h9
  refine ⟨augIndexedFieldCode (Fin 9 → Bool) (by omega) hhelper T (fun _ => H) hT,
    augIndexedFieldCode_isZeroError _ _ _ _ _ _,
    by change Fintype.card (Fin 9 → Bool) = 512; exact hcard512, card_fieldMsgType n⟩

/-! ## Part 5: Five-Bit Matrix-Selection Covering (`24 ≤ 32 = 2^5` Choices) -/

lemma bad_matrix_card_lt {n : ℕ} (E : Finset (Fin (4 * n)))
    [DecidablePred (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)] :
    (Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card * 2 ^ (2 * n) <
      2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := by
  classical
  let Supp := Finset.univ.filter (fun v : Fin (4 * n) → GF8 => (∀ i, i ∉ E → v i = 0) ∧ v ≠ 0)
  have hsub : Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E) ⊆
      Supp.biUnion (fun v => Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)) := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndromeGoodOn, not_forall] at hH
    rcases hH with ⟨v, hvSupp, hvKer, hvNe⟩
    simp only [Finset.mem_biUnion, Supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, ⟨hvSupp, hvNe⟩, hvKer⟩
  have hSupp_lt : Supp.card < 2 ^ (3 * E.card) := by
    have hss : Supp ⊂ Finset.univ.filter (fun v : Fin (4 * n) → GF8 => ∀ i, i ∉ E → v i = 0) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => by simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1, ?_⟩
      intro heq
      have h0mem : (0 : Fin (4 * n) → GF8) ∈ Supp := by
        rw [heq]; simp
      simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at h0mem
      exact h0mem.2 rfl
    have hlt := Finset.card_lt_card hss
    have hcard_eq : (Finset.univ.filter (fun v : Fin (4 * n) → GF8 => ∀ i, i ∉ E → v i = 0)).card =
        2 ^ (3 * E.card) := by
      rw [← Fintype.card_subtype]
      exact card_supported_gf8 E
    omega
  have hMpos : 0 < Fintype.card (SyndromeMatrix n) := Fintype.card_pos
  calc (Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card * 2 ^ (2 * n)
      ≤ (Supp.biUnion (fun v => Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0))).card * 2 ^ (2 * n) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ v ∈ Supp, (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)).card) * 2 ^ (2 * n) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ v ∈ Supp, 2 ^ (2 * n) * (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)).card := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _; ring
    _ = ∑ _v ∈ Supp, Fintype.card (SyndromeMatrix n) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hvnz : Function.uncurry v ≠ 0 := by
          intro h0; apply hv.2; funext i j; exact congrFun h0 (i, j)
        exact card_kernel_matrices (Function.uncurry v) hvnz
    _ = Supp.card * Fintype.card (SyndromeMatrix n) := by simp
    _ < 2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := Nat.mul_lt_mul_of_pos_right hSupp_lt hMpos

private lemma nat_prod_lt_prod {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfa : f a < g a := h a (Finset.mem_cons_self a t)
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hfa
      · have iht := ih ht (fun i hi => h i (Finset.mem_cons_of_mem hi))
        exact Nat.mul_lt_mul'' hfa iht

def shiftConst {n : ℕ} (a : GF8) : VecGF8 n := fun _ => a

lemma exists_24_matrix_cover {n : ℕ} :
    ∃ F : GF8 × Fin 3 → SyndromeMatrix n,
      ∀ z : VecGF8 n, ∃ ar : GF8 × Fin 3, syndromeGoodOn (F ar) (zeroSet (z + shiftConst ar.1)) := by
  classical
  let Fam := GF8 × Fin 3 → SyndromeMatrix n
  let uncov (F : Fam) : ℕ :=
    (Finset.univ.filter (fun z : VecGF8 n => ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (zeroSet (z + shiftConst ar.1)))).card
  have hbad_lt : ∀ z : VecGF8 n,
      (Finset.univ.filter (fun F : Fam => ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (zeroSet (z + shiftConst ar.1)))).card *
        2 ^ (12 * n) < Fintype.card Fam := by
    intro z
    let E (a : GF8) : Finset (Fin (4 * n)) := zeroSet (z + shiftConst a)
    let badM (a : GF8) : Finset (SyndromeMatrix n) :=
      Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H (E a))
    have hEsum : ∑ a : GF8, (E a).card = 4 * n := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (4 * n))))
        (t := (Finset.univ : Finset GF8)) (f := z) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hfib
      calc ∑ a : GF8, (E a).card
          = ∑ a : GF8, (Finset.univ.filter (fun i : Fin (4 * n) => z i = a)).card := by
            apply Finset.sum_congr rfl
            intro a _
            congr 1; ext i
            dsimp only [E, zeroSet, shiftConst]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
            exact (gf8_eq_iff_add_eq_zero (z i) a).symm
        _ = 4 * n := hfib.symm
    have hcard_badF :
        (Finset.univ.filter (fun F : Fam => ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (E ar.1))).card =
          ∏ a : GF8, (badM a).card ^ 3 := by
      have hcard1 :
          (Finset.univ.filter (fun F : Fam => ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (E ar.1))).card =
            Fintype.card ((ar : GF8 × Fin 3) → {H : SyndromeMatrix n // H ∈ badM ar.1}) := by
        refine Finset.card_bij (fun F hF ar => ⟨F ar, by
          simp only [badM, Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
          exact hF ar⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro F₁ _ F₂ _ heq
          funext ar; exact congrArg Subtype.val (congrFun heq ar)
        · intro g _
          refine ⟨fun ar => (g ar).1, ?_, funext (fun ar => Subtype.ext rfl)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro ar
          have hmem := (g ar).2
          simp only [badM, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem
      rw [hcard1, Fintype.card_pi, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro a _
      simp [Fintype.card_coe]
    have hprod_lt :
        (∏ a : GF8, ((badM a).card * 2 ^ (2 * n)) ^ 3) <
          ∏ a : GF8, (2 ^ (3 * (E a).card) * Fintype.card (SyndromeMatrix n)) ^ 3 :=
      nat_prod_lt_prod Finset.univ Finset.univ_nonempty _ _
        (fun a _ => Nat.pow_lt_pow_left (bad_matrix_card_lt (E a)) (by norm_num))
    have hlhs : (∏ a : GF8, ((badM a).card * 2 ^ (2 * n)) ^ 3) =
        (∏ a : GF8, (badM a).card ^ 3) * 2 ^ (48 * n) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_gf8,
        ← pow_mul]
      congr 2; ring
    have hrhs : (∏ a : GF8, (2 ^ (3 * (E a).card) * Fintype.card (SyndromeMatrix n)) ^ 3) =
        2 ^ (36 * n) * Fintype.card Fam := by
      have hFam_card : Fintype.card Fam = (Fintype.card (SyndromeMatrix n)) ^ 24 := by
        dsimp only [Fam]
        rw [Fintype.card_fun, Fintype.card_prod, card_gf8, Fintype.card_fin]
      calc ∏ a : GF8, (2 ^ (3 * (E a).card) * Fintype.card (SyndromeMatrix n)) ^ 3
          = (∏ a : GF8, 2 ^ (9 * (E a).card)) * (∏ _a : GF8, Fintype.card (SyndromeMatrix n) ^ 3) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro a _
            rw [mul_pow, ← pow_mul]; congr 2; ring
        _ = 2 ^ (∑ a : GF8, 9 * (E a).card) * Fintype.card (SyndromeMatrix n) ^ 24 := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, card_gf8, ← pow_mul]
        _ = 2 ^ (9 * ∑ a : GF8, (E a).card) * Fintype.card Fam := by
            rw [← Finset.mul_sum, hFam_card]
        _ = 2 ^ (36 * n) * Fintype.card Fam := by
            rw [hEsum]; congr 2; ring
    rw [hlhs, hrhs, ← hcard_badF] at hprod_lt
    have h2 : 2 ^ (48 * n) = 2 ^ (12 * n) * 2 ^ (36 * n) := by rw [← pow_add]; congr 1; ring
    rw [h2, ← mul_assoc, mul_comm (2 ^ (36 * n))] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hsum_lt : (∑ F : Fam, uncov F) * 2 ^ (12 * n) < 2 ^ (12 * n) * Fintype.card Fam := by
    have hswap : ∑ F : Fam, uncov F =
        ∑ z : VecGF8 n, (Finset.univ.filter (fun F : Fam =>
          ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (zeroSet (z + shiftConst ar.1)))).card := by
      simp only [uncov, Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap, Finset.sum_mul]
    calc ∑ z : VecGF8 n, (Finset.univ.filter (fun F : Fam =>
            ∀ ar : GF8 × Fin 3, ¬ syndromeGoodOn (F ar) (zeroSet (z + shiftConst ar.1)))).card * 2 ^ (12 * n)
        < ∑ _z : VecGF8 n, Fintype.card Fam :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ => hbad_lt z)
      _ = Fintype.card (VecGF8 n) * Fintype.card Fam := by simp
      _ = 2 ^ (12 * n) * Fintype.card Fam := by rw [card_vecGF8]
  have hsum_lt' : ∑ F : Fam, uncov F < Fintype.card Fam := by
    rw [mul_comm (2 ^ (12 * n))] at hsum_lt
    exact Nat.lt_of_mul_lt_mul_right hsum_lt
  by_contra hno
  push Not at hno
  have hge1 : ∀ F : Fam, 1 ≤ uncov F := by
    intro F; obtain ⟨z, hz⟩ := hno F
    exact Finset.card_pos.mpr ⟨z, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hz⟩
  have hsum_ge : Fintype.card Fam ≤ ∑ F : Fam, uncov F := by
    calc Fintype.card Fam = ∑ _F : Fam, 1 := by simp
      _ ≤ ∑ F : Fam, uncov F := Finset.sum_le_sum (fun F _ => hge1 F)
  omega

def pairToFin32 (ar : GF8 × Fin 3) : Fin 32 :=
  ⟨3 * (gf8ToFin ar.1).val + ar.2.val, by
    have h1 := (gf8ToFin ar.1).isLt
    have h2 := ar.2.isLt
    omega⟩

def fin32ToPair (j : Fin 32) : GF8 × Fin 3 :=
  if h : j.val < 24 then
    (gf8OfFin ⟨j.val / 3, by omega⟩, ⟨j.val % 3, Nat.mod_lt _ (by norm_num)⟩)
  else (0, 0)

lemma fin32ToPair_pairToFin32 (ar : GF8 × Fin 3) : fin32ToPair (pairToFin32 ar) = ar := by
  rcases ar with ⟨a, r⟩
  dsimp only [fin32ToPair, pairToFin32]
  have hlt : 3 * (gf8ToFin a).val + r.val < 24 := by
    have h1 := (gf8ToFin a).isLt; have h2 := r.isLt; omega
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  apply Prod.ext
  · have hdiv : (⟨(3 * (gf8ToFin a).val + r.val) / 3, by omega⟩ : Fin 8) = gf8ToFin a := by
      apply Fin.ext; dsimp only; have h2 := r.isLt; omega
    rw [hdiv, gf8OfFin_gf8ToFin]
  · apply Fin.ext; dsimp only; have h2 := r.isLt; omega

theorem aug_five_bit_exists (δ : ℝ) (n : ℕ) (_hn : 0 < n) (h5 : 5 ≤ δ * ((n + 1 : ℕ) : ℝ)) :
    ∃ code : AugNetworkCode δ (n + 1),
      IsAugZeroError code ∧
      @Fintype.card (code.Alp .g_r) (code.instFinAlp .g_r) = 32 ∧
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s)) := by
  obtain ⟨F, hF⟩ := exists_24_matrix_cover (n := n)
  let shiftOf : Fin 32 → VecGF8 n := fun j => shiftConst (fin32ToPair j).1
  let matOf : Fin 32 → SyndromeMatrix n := fun j => F (fin32ToPair j)
  have hcov : ∀ z : VecGF8 n, ∃ j : Fin 32, syndromeGoodOn (matOf j) (zeroSet (z + shiftOf j)) := by
    intro z
    obtain ⟨ar, har⟩ := hF z
    refine ⟨pairToFin32 ar, ?_⟩
    dsimp only [matOf, shiftOf]
    rwa [fin32ToPair_pairToFin32]
  have hhelper : (Fintype.card (Fin 32) : ℝ) ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)) := by
    rw [Fintype.card_fin]
    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (δ * ((n + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h5
  refine ⟨augIndexedFieldCode (Fin 32) (by rw [Fintype.card_fin]; norm_num) hhelper shiftOf matOf hcov,
    augIndexedFieldCode_isZeroError _ _ _ _ _ _,
    by change Fintype.card (Fin 32) = 32; exact Fintype.card_fin 32, card_fieldMsgType n⟩

theorem bVec_mem_augZero (δ : ℝ) (hδ : 0 < δ) : bVec ∈ AugZeroErrorRegion δ := by
  apply subset_closure
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (5 / δ)
  let nSeq : ℕ → ℕ := fun k => k + N₀ + 1 + 1
  have hmono : StrictMono nSeq := fun _ _ hab => by dsimp only [nSeq]; omega
  have hpos : ∀ k, 0 < nSeq k := fun k => by dsimp only [nSeq]; omega
  have h5 : ∀ k, 5 ≤ δ * ((k + N₀ + 1 + 1 : ℕ) : ℝ) := by
    intro k
    have hgt : 5 / δ < ((k + N₀ + 1 + 1 : ℕ) : ℝ) := by
      have hk : (N₀ : ℝ) ≤ ((k + N₀ + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ k + N₀ + 1 + 1)
      linarith
    have hmul := mul_lt_mul_of_pos_left hgt hδ
    field_simp [ne_of_gt hδ] at hmul
    linarith
  have hex : ∀ k : ℕ, ∃ code : AugNetworkCode δ (nSeq k),
      IsAugZeroError code ∧
      ∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ ((k + N₀ + 1) * srcCap s) := by
    intro k
    obtain ⟨code, hze, _, hcards⟩ := aug_five_bit_exists δ (k + N₀ + 1) (by omega) (h5 k)
    exact ⟨code, hze, hcards⟩
  refine ⟨fun s => by cases s <;> dsimp [bVec, srcCap] <;> norm_num,
    nSeq, hmono, hpos, fun k => (hex k).choose, fun k => (hex k).choose_spec.1, ?_⟩
  intro s ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (24 / ε)
  refine ⟨K₀, fun k hk => ?_⟩
  unfold augCodeRate
  rw [Nat.cast_ofNat, (hex k).choose_spec.2 s]
  have hcast : ((2 ^ ((k + N₀ + 1) * srcCap s) : ℕ) : ℝ) = (2 : ℝ) ^ ((k + N₀ + 1) * srcCap s) := by
    push_cast; rfl
  rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hpos k)
  rw [le_div_iff₀ hn_pos]
  have hcap_le : (bVec s : ℝ) ≤ 24 := by cases s <;> dsimp [bVec, srcCap] <;> norm_num
  have hK_le : (K₀ : ℝ) ≤ (nSeq k : ℝ) := by dsimp only [nSeq]; exact_mod_cast (by omega : K₀ ≤ k + N₀ + 1 + 1)
  have hεn : 24 < ε * (nSeq k : ℝ) := by
    have h1 : 24 / ε < (nSeq k : ℝ) := lt_of_lt_of_le hK₀ hK_le
    have h2 := mul_lt_mul_of_pos_left h1 hε
    field_simp [ne_of_gt hε] at h2
    linarith
  have hEq : (((k + N₀ + 1) * srcCap s : ℕ) : ℝ) = ((nSeq k : ℝ) - 1) * bVec s := by
    dsimp only [nSeq, bVec]; push_cast; ring
  rw [hEq]
  nlinarith

/-! ## Part 6: Augmented Upper Bounds, Sum Capacity `72`, Vanishing Continuity, and `1/9` Gap -/

lemma one_sub_augAvgError_mul_card {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := Classical.decPred (augCodeError code)
    (1 - augAvgError code) * (Fintype.card (∀ s, code.M s) : ℝ) =
      ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instNeM
  let _ := Classical.decPred (augCodeError code)
  have hpos : (0 : ℝ) < (Fintype.card (∀ s, code.M s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ∀ s, code.M s)
  unfold augAvgError
  have hpart : (Finset.univ.filter (augCodeError code)).card +
      (Finset.univ.filter (fun msg => ¬ augCodeError code msg)).card =
      Fintype.card (∀ s, code.M s) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ msg : ∀ s, code.M s,
        (if augCodeError code msg then 1 else 0) + (if ¬ augCodeError code msg then 1 else 0) = 1 := by
      intro msg; by_cases h : augCodeError code msg <;> simp [h]
    simp_rw [h1]; simp
  have hpartR : ((Finset.univ.filter (augCodeError code)).card : ℝ) +
      ((Finset.univ.filter (fun msg => ¬ augCodeError code msg)).card : ℝ) =
      (Fintype.card (∀ s, code.M s) : ℝ) := by exact_mod_cast hpart
  field_simp [ne_of_gt hpos]
  linarith

lemma aug_card_msg_prod {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    Fintype.card (∀ s, code.M s) =
      Fintype.card (code.M .C) * Fintype.card (code.M .X) *
      Fintype.card (code.M .Y) * Fintype.card (code.M .K) := by
  dsimp only
  let _ := code.instFinM
  rw [Fintype.card_congr (msgEquivProd code.M)]
  simp [Fintype.card_prod, mul_assoc]

lemma aug_good_bound_C {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (augCodeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card ≤
      Fintype.card (code.M .X) * Fintype.card (code.M .Y) * Fintype.card (code.M .K) *
      Fintype.card (code.Alp (.ofDel (.old .qW_TC))) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (augCodeError code)
  let eC := msgEquivC code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .C × (code.M .X × code.M .Y × code.M .K) =>
        ¬ augCodeError code (eC.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eC msg) ?_ (fun _ _ _ _ h => eC.injective h) ?_
    · intro msg hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa [eC] using hm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eC.symm p, by simp [hp], eC.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .C × (code.M .X × code.M .Y × code.M .K) → code.Alp (.ofDel (.old .qW_TC)) :=
    fun p => evalAugEdge code (eC.symm p) (.ofDel (.old .qW_TC))
  let g : code.Alp (.ofDel (.old .qW_TC)) × (code.M .X × code.M .Y × code.M .K) → code.M .C :=
    fun ⟨w, x, y, k⟩ =>
      let rIn : AugVertexInput code.M code.Alp .rNode :=
        let gIn : AugVertexInput code.M code.Alp .gNode := fun ⟨e, he⟩ =>
          match e, he with
          | .ofDel .sX_g, _ => code.enc (.ofDel .sX_g) x
          | .ofDel .sY_g, _ => code.enc (.ofDel .sY_g) y
        fun ⟨e, he⟩ =>
          match e, he with
          | .ofDel .sX_r, _ => code.enc (.ofDel .sX_r) x
          | .g_r, _ => code.enc .g_r gIn
      code.dec .T_C (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .qW_TC), _ => w
        | .ofDel (.old .sX_TC), _ => code.enc (.ofDel (.old .sX_TC)) rIn
        | .ofDel (.old .sY_TC), _ => code.enc (.ofDel (.old .sY_TC)) y
        | .ofDel (.old .sK_TC), _ => code.enc (.ofDel (.old .sK_TC)) k)
  have hrec : ∀ c b, ¬ augCodeError code (eC.symm (c, b)) → g (f (c, b), b) = c := by
    intro c ⟨x, y, k⟩ hok
    have hTC : evalAugSink code .T_C (eC.symm (c, x, y, k)) = c := by
      by_contra hne; exact hok ⟨.T_C, hne⟩
    have hEq : g (f (c, x, y, k), x, y, k) = evalAugSink code .T_C (eC.symm (c, x, y, k)) := by
      dsimp only [g, f, evalAugSink]
      congr 1; funext ⟨e, he⟩
      cases e with
      | g_r => cases he
      | ofDel d => cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' => cases e' <;> cases he <;> rfl
    rw [hEq, hTC]
  simpa [Fintype.card_prod, mul_assoc] using card_filter_le_mul_of_recover f g _ hrec

lemma aug_good_bound_K {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (augCodeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .X) * Fintype.card (code.M .Y) *
      Fintype.card (code.Alp (.ofDel (.old .qW_LA))) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (augCodeError code)
  let eK := msgEquivK code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .K × (code.M .C × code.M .X × code.M .Y) =>
        ¬ augCodeError code (eK.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eK msg) ?_ (fun _ _ _ _ h => eK.injective h) ?_
    · intro msg hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa [eK] using hm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eK.symm p, by simp [hp], eK.apply_symm_apply p⟩
  rw [hcard]
  obtain ⟨k₀⟩ := code.instNeM .K
  let f : code.M .K × (code.M .C × code.M .X × code.M .Y) → code.Alp (.ofDel (.old .qW_LA)) :=
    fun p => evalAugEdge code (eK.symm p) (.ofDel (.old .qW_LA))
  let g : code.Alp (.ofDel (.old .qW_LA)) × (code.M .C × code.M .X × code.M .Y) → code.M .K :=
    fun ⟨w, c, x, y⟩ =>
      code.dec .L_A (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .qW_LA), _ => w
        | .ofDel (.old .qA_LA), _ => evalAugEdge code (mkMsg c x y k₀) (.ofDel (.old .qA_LA))
        | .ofDel (.old .qU_LA), _ => evalAugEdge code (mkMsg c x y k₀) (.ofDel (.old .qU_LA)))
  have hrec : ∀ k b, ¬ augCodeError code (eK.symm (k, b)) → g (f (k, b), b) = k := by
    intro k ⟨c, x, y⟩ hok
    have hLA : evalAugSink code .L_A (eK.symm (k, c, x, y)) = k := by
      by_contra hne; exact hok ⟨.L_A, hne⟩
    have hEq : g (f (k, c, x, y), c, x, y) = evalAugSink code .L_A (eK.symm (k, c, x, y)) := by
      dsimp only [g, f, evalAugSink]
      congr 1; funext ⟨e, he⟩
      cases e with
      | g_r => cases he
      | ofDel d => cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' => cases e' <;> cases he <;> rfl
    rw [hEq, hLA]
  simpa [Fintype.card_prod, mul_assoc] using card_filter_le_mul_of_recover f g _ hrec

lemma aug_good_bound_X {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (augCodeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .Y) * Fintype.card (code.M .K) *
      Fintype.card (code.Alp (.ofDel (.old .sX_pA))) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (augCodeError code)
  let eX := msgEquivX code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .X × (code.M .C × code.M .Y × code.M .K) =>
        ¬ augCodeError code (eX.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eX msg) ?_ (fun _ _ _ _ h => eX.injective h) ?_
    · intro msg hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa [eX] using hm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eX.symm p, by simp [hp], eX.apply_symm_apply p⟩
  rw [hcard]
  obtain ⟨x₀⟩ := code.instNeM .X
  let f : code.M .X × (code.M .C × code.M .Y × code.M .K) → code.Alp (.ofDel (.old .sX_pA)) :=
    fun p => evalAugEdge code (eX.symm p) (.ofDel (.old .sX_pA))
  let g : code.Alp (.ofDel (.old .sX_pA)) × (code.M .C × code.M .Y × code.M .K) → code.M .X :=
    fun ⟨w, c, y, k⟩ =>
      let bnAVal : code.Alp (.ofDel (.old .bnA)) := code.enc (.ofDel (.old .bnA)) (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .sC_pA), _ => code.enc (.ofDel (.old .sC_pA)) c
        | .ofDel (.old .sX_pA), _ => w)
      (code.dec .T (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .qA_T), _ => code.enc (.ofDel (.old .qA_T)) (fun ⟨e', he'⟩ =>
            match e', he' with | .ofDel (.old .bnA), _ => bnAVal)
        | .ofDel (.old .qB_T), _ => evalAugEdge code (mkMsg c x₀ y k) (.ofDel (.old .qB_T)))).2.1
  have hrec : ∀ x b, ¬ augCodeError code (eX.symm (x, b)) → g (f (x, b), b) = x := by
    intro x ⟨c, y, k⟩ hok
    have hT : evalAugSink code .T (eX.symm (x, c, y, k)) = (c, x, y) := by
      by_contra hne; exact hok ⟨.T, hne⟩
    have hEq : g (f (x, c, y, k), c, y, k) = (evalAugSink code .T (eX.symm (x, c, y, k))).2.1 := by
      dsimp only [g, f, evalAugSink]
      congr 3; funext ⟨e, he⟩
      cases e with
      | g_r => cases he
      | ofDel d => cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' => cases e' <;> cases he <;> rfl
    rw [hEq, hT]
  simpa [Fintype.card_prod, mul_assoc] using card_filter_le_mul_of_recover f g _ hrec

lemma aug_good_bound_Y {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (augCodeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .X) * Fintype.card (code.M .K) *
      (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) * Fintype.card (code.Alp .g_r)) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (augCodeError code)
  let eY := msgEquivY code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .Y × (code.M .C × code.M .X × code.M .K) =>
        ¬ augCodeError code (eY.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eY msg) ?_ (fun _ _ _ _ h => eY.injective h) ?_
    · intro msg hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa [eY] using hm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eY.symm p, by simp [hp], eY.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .Y × (code.M .C × code.M .X × code.M .K) →
      code.Alp (.ofDel (.old .sY_pB)) × code.Alp .g_r :=
    fun p => (evalAugEdge code (eY.symm p) (.ofDel (.old .sY_pB)), evalAugEdge code (eY.symm p) .g_r)
  let g : (code.Alp (.ofDel (.old .sY_pB)) × code.Alp .g_r) × (code.M .C × code.M .X × code.M .K) → code.M .Y :=
    fun ⟨⟨wY, wG⟩, c, x, _k⟩ =>
      let rIn : AugVertexInput code.M code.Alp .rNode := fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel .sX_r, _ => code.enc (.ofDel .sX_r) x
        | .g_r, _ => wG
      let bnAVal : code.Alp (.ofDel (.old .bnA)) := code.enc (.ofDel (.old .bnA)) (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .sC_pA), _ => code.enc (.ofDel (.old .sC_pA)) c
        | .ofDel (.old .sX_pA), _ => code.enc (.ofDel (.old .sX_pA)) rIn)
      let bnBVal : code.Alp (.ofDel (.old .bnB)) := code.enc (.ofDel (.old .bnB)) (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .sC_pB), _ => code.enc (.ofDel (.old .sC_pB)) c
        | .ofDel (.old .sY_pB), _ => wY)
      (code.dec .T (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .qA_T), _ => code.enc (.ofDel (.old .qA_T)) (fun ⟨e', he'⟩ =>
            match e', he' with | .ofDel (.old .bnA), _ => bnAVal)
        | .ofDel (.old .qB_T), _ => code.enc (.ofDel (.old .qB_T)) (fun ⟨e', he'⟩ =>
            match e', he' with | .ofDel (.old .bnB), _ => bnBVal))).2.2
  have hrec : ∀ y b, ¬ augCodeError code (eY.symm (y, b)) → g (f (y, b), b) = y := by
    intro y ⟨c, x, k⟩ hok
    have hT : evalAugSink code .T (eY.symm (y, c, x, k)) = (c, x, y) := by
      by_contra hne; exact hok ⟨.T, hne⟩
    have hEq : g (f (y, c, x, k), c, x, k) = (evalAugSink code .T (eY.symm (y, c, x, k))).2.2 := by
      dsimp only [g, f, evalAugSink]
      congr 3; funext ⟨e, he⟩
      cases e with
      | g_r => cases he
      | ofDel d => cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' => cases e' <;> cases he <;> rfl
    rw [hEq, hT]
  simpa [Fintype.card_prod, mul_assoc] using card_filter_le_mul_of_recover f g _ hrec

def msgEquivXY (M : Source → Type) : (∀ s, M s) ≃ (M .X × M .Y) × (M .C × M .K) where
  toFun msg := ((msg .X, msg .Y), (msg .C, msg .K))
  invFun p := mkMsg p.2.1 p.1.1 p.1.2 p.2.2
  left_inv msg := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨⟨x, y⟩, ⟨c, k⟩⟩; rfl

lemma aug_good_bound_XY {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (augCodeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .K) *
      (Fintype.card (code.Alp (.ofDel (.old .sX_pA))) * Fintype.card (code.Alp (.ofDel (.old .sY_pB)))) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (augCodeError code)
  let eXY := msgEquivXY code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card =
      (Finset.univ.filter (fun p : (code.M .X × code.M .Y) × (code.M .C × code.M .K) =>
        ¬ augCodeError code (eXY.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eXY msg) ?_ (fun _ _ _ _ h => eXY.injective h) ?_
    · intro msg hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; simpa [eXY] using hm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eXY.symm p, by simp [hp], eXY.apply_symm_apply p⟩
  rw [hcard]
  let f : (code.M .X × code.M .Y) × (code.M .C × code.M .K) →
      code.Alp (.ofDel (.old .sX_pA)) × code.Alp (.ofDel (.old .sY_pB)) :=
    fun p => (evalAugEdge code (eXY.symm p) (.ofDel (.old .sX_pA)),
              evalAugEdge code (eXY.symm p) (.ofDel (.old .sY_pB)))
  let g : (code.Alp (.ofDel (.old .sX_pA)) × code.Alp (.ofDel (.old .sY_pB))) ×
      (code.M .C × code.M .K) → code.M .X × code.M .Y :=
    fun ⟨⟨wX, wY⟩, c, _k⟩ =>
      let bnAVal : code.Alp (.ofDel (.old .bnA)) := code.enc (.ofDel (.old .bnA)) (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .sC_pA), _ => code.enc (.ofDel (.old .sC_pA)) c
        | .ofDel (.old .sX_pA), _ => wX)
      let bnBVal : code.Alp (.ofDel (.old .bnB)) := code.enc (.ofDel (.old .bnB)) (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .sC_pB), _ => code.enc (.ofDel (.old .sC_pB)) c
        | .ofDel (.old .sY_pB), _ => wY)
      (code.dec .T (fun ⟨e, he⟩ =>
        match e, he with
        | .ofDel (.old .qA_T), _ => code.enc (.ofDel (.old .qA_T)) (fun ⟨e', he'⟩ =>
            match e', he' with | .ofDel (.old .bnA), _ => bnAVal)
        | .ofDel (.old .qB_T), _ => code.enc (.ofDel (.old .qB_T)) (fun ⟨e', he'⟩ =>
            match e', he' with | .ofDel (.old .bnB), _ => bnBVal))).2
  have hrec : ∀ xy b, ¬ augCodeError code (eXY.symm (xy, b)) → g (f (xy, b), b) = xy := by
    intro ⟨x, y⟩ ⟨c, k⟩ hok
    have hT : evalAugSink code .T (eXY.symm ((x, y), c, k)) = (c, x, y) := by
      by_contra hne; exact hok ⟨.T, hne⟩
    have hEq : g (f ((x, y), c, k), c, k) = (evalAugSink code .T (eXY.symm ((x, y), c, k))).2 := by
      dsimp only [g, f, evalAugSink]
      congr 2; funext ⟨e, he⟩
      cases e with
      | g_r => cases he
      | ofDel d => cases d with
        | sX_r | sX_g | sY_g => cases he
        | old e' => cases e' <;> cases he <;> rfl
    rw [hEq, hT]
  simpa [Fintype.card_prod, mul_assoc] using card_filter_le_mul_of_recover f g _ hrec

lemma aug_finite_rate_bounds {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (herr : augAvgError code < 1) :
    (1 - augAvgError code) * (@Fintype.card (code.M .C) (code.instFinM .C) : ℝ) ≤ (2 : ℝ) ^ (n * 24) ∧
    (1 - augAvgError code) * (@Fintype.card (code.M .X) (code.instFinM .X) : ℝ) ≤ (2 : ℝ) ^ (n * 12) ∧
    (1 - augAvgError code) * (@Fintype.card (code.M .Y) (code.instFinM .Y) : ℝ) ≤
      (2 : ℝ) ^ ((12 + δ) * (n : ℝ)) ∧
    (1 - augAvgError code) * (@Fintype.card (code.M .K) (code.instFinM .K) : ℝ) ≤ (2 : ℝ) ^ (n * 24) ∧
    (1 - augAvgError code) * ((@Fintype.card (code.M .X) (code.instFinM .X) : ℝ) *
      (@Fintype.card (code.M .Y) (code.instFinM .Y) : ℝ)) ≤ (2 : ℝ) ^ (n * 24) := by
  classical
  let _ := code.instFinM
  let _ := code.instNeM
  let _ := code.instFinAlp
  have _ := herr
  have hposC : (0 : ℝ) < Fintype.card (code.M .C) := by exact_mod_cast Fintype.card_pos (α := code.M .C)
  have hposX : (0 : ℝ) < Fintype.card (code.M .X) := by exact_mod_cast Fintype.card_pos (α := code.M .X)
  have hposY : (0 : ℝ) < Fintype.card (code.M .Y) := by exact_mod_cast Fintype.card_pos (α := code.M .Y)
  have hposK : (0 : ℝ) < Fintype.card (code.M .K) := by exact_mod_cast Fintype.card_pos (α := code.M .K)
  have htot : (1 - augAvgError code) *
      (Fintype.card (code.M .C) * Fintype.card (code.M .X) *
       Fintype.card (code.M .Y) * Fintype.card (code.M .K) : ℝ) =
      ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) := by
    have h1 := one_sub_augAvgError_mul_card code
    have h2 := aug_card_msg_prod code
    dsimp only at h1 h2
    rw [h2] at h1
    push_cast at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hb : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
        (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
        (2 : ℝ) ^ (n * 24) := by
      have h1 : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
          (Fintype.card (code.Alp (.ofDel (.old .qW_TC))) : ℝ) := by exact_mod_cast aug_good_bound_C code
      have h2 : (Fintype.card (code.Alp (.ofDel (.old .qW_TC))) : ℝ) ≤ (2 : ℝ) ^ (n * 24) := by
        exact_mod_cast code.cap_del_ok (.old .qW_TC)
      nlinarith [mul_nonneg (mul_nonneg (le_of_lt hposX) (le_of_lt hposY)) (le_of_lt hposK)]
    have hden : (0 : ℝ) < (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) := by positivity
    nlinarith
  · have hb : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
        (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
        (2 : ℝ) ^ (n * 12) := by
      have h1 : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
          (Fintype.card (code.Alp (.ofDel (.old .sX_pA))) : ℝ) := by exact_mod_cast aug_good_bound_X code
      have h2 : (Fintype.card (code.Alp (.ofDel (.old .sX_pA))) : ℝ) ≤ (2 : ℝ) ^ (n * 12) := by
        exact_mod_cast code.cap_del_ok (.old .sX_pA)
      nlinarith [mul_nonneg (mul_nonneg (le_of_lt hposC) (le_of_lt hposY)) (le_of_lt hposK)]
    have hden : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .Y) : ℝ) * (Fintype.card (code.M .K) : ℝ) := by positivity
    nlinarith
  · have hb : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
        (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
        (2 : ℝ) ^ ((12 + δ) * (n : ℝ)) := by
      have h1 : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
          ((Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ) * (Fintype.card (code.Alp .g_r) : ℝ)) := by
        exact_mod_cast aug_good_bound_Y code
      have h2a : (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ) ≤ (2 : ℝ) ^ ((n * 12 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast code.cap_del_ok (.old .sY_pB)
      have h2b : (Fintype.card (code.Alp .g_r) : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
        simpa only [Nat.cast_ofNat] using code.cap_helper_ok
      have h2 : (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ) * (Fintype.card (code.Alp .g_r) : ℝ) ≤
          (2 : ℝ) ^ ((12 + δ) * (n : ℝ)) := by
        calc _ ≤ (2 : ℝ) ^ ((n * 12 : ℕ) : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) :=
              mul_le_mul h2a h2b (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (((n * 12 : ℕ) : ℝ) + δ * (n : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ ((12 + δ) * (n : ℝ)) := by congr 1; push_cast; ring
      nlinarith [mul_nonneg (mul_nonneg (le_of_lt hposC) (le_of_lt hposX)) (le_of_lt hposK)]
    have hden : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .K) : ℝ) := by positivity
    nlinarith
  · have hb : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
        (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
        (2 : ℝ) ^ (n * 24) := by
      have h1 : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
          (Fintype.card (code.Alp (.ofDel (.old .qW_LA))) : ℝ) := by exact_mod_cast aug_good_bound_K code
      have h2 : (Fintype.card (code.Alp (.ofDel (.old .qW_LA))) : ℝ) ≤ (2 : ℝ) ^ (n * 24) := by
        exact_mod_cast code.cap_del_ok (.old .qW_LA)
      nlinarith [mul_nonneg (mul_nonneg (le_of_lt hposC) (le_of_lt hposX)) (le_of_lt hposY)]
    have hden : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) := by positivity
    nlinarith
  · have hb : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
        (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .K) : ℝ) * (2 : ℝ) ^ (n * 24) := by
      have h1 : ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ augCodeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .K) : ℝ) *
          ((Fintype.card (code.Alp (.ofDel (.old .sX_pA))) : ℝ) *
           (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ)) := by exact_mod_cast aug_good_bound_XY code
      have h2a : (Fintype.card (code.Alp (.ofDel (.old .sX_pA))) : ℝ) ≤ (2 : ℝ) ^ (n * 12) := by
        exact_mod_cast code.cap_del_ok (.old .sX_pA)
      have h2b : (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ) ≤ (2 : ℝ) ^ (n * 12) := by
        exact_mod_cast code.cap_del_ok (.old .sY_pB)
      have h2 : (Fintype.card (code.Alp (.ofDel (.old .sX_pA))) : ℝ) *
          (Fintype.card (code.Alp (.ofDel (.old .sY_pB))) : ℝ) ≤ (2 : ℝ) ^ (n * 24) := by
        calc _ ≤ (2 : ℝ) ^ (n * 12) * (2 : ℝ) ^ (n * 12) := mul_le_mul h2a h2b (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (n * 24) := by rw [← pow_add]; congr 1; ring
      nlinarith [mul_nonneg (le_of_lt hposC) (le_of_lt hposK)]
    have hden : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .K) : ℝ) := by positivity
    nlinarith

private lemma rate_le_of_mul_le_rpow {n : ℕ} (hn : 0 < n) {eps M B : ℝ}
    (heps : eps ≤ 1 / 2) (hM : 0 < M) (hbd : (1 - eps) * M ≤ (2 : ℝ) ^ (B * (n : ℝ))) :
    Real.logb 2 M / (n : ℝ) ≤ B + 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h12 : (1 / 2 : ℝ) * M ≤ (2 : ℝ) ^ (B * (n : ℝ)) := by nlinarith
  have hMle : M ≤ (2 : ℝ) ^ (B * (n : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
  have hlog : Real.logb 2 M ≤ B * (n : ℝ) + 1 := by
    calc Real.logb 2 M ≤ Real.logb 2 ((2 : ℝ) ^ (B * (n : ℝ) + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hM hMle
      _ = B * (n : ℝ) + 1 := Real.logb_rpow (by norm_num) (by norm_num)
  rw [div_le_iff₀ hnR]
  have hmul : (B + 1 / (n : ℝ)) * (n : ℝ) = B * (n : ℝ) + 1 := by field_simp [ne_of_gt hnR]
  linarith

theorem augVanishing_outer_bounds (δ : ℝ) (_hδ : 0 ≤ δ) :
    ∀ r ∈ AugVanishingErrorRegion δ,
      (∀ s : Source, 0 ≤ r s) ∧ r .C ≤ 24 ∧ r .X ≤ 12 ∧ r .Y ≤ 12 + δ ∧ r .K ≤ 24 ∧ r .X + r .Y ≤ 24 := by
  let S : Set (Source → ℝ) :=
    {r | (∀ s : Source, 0 ≤ r s) ∧ r .C ≤ 24 ∧ r .X ≤ 12 ∧ r .Y ≤ 12 + δ ∧ r .K ≤ 24 ∧ r .X + r .Y ≤ 24}
  have hclosed : IsClosed S := by
    have hnn : IsClosed {r : Source → ℝ | ∀ s : Source, 0 ≤ r s} := by
      have : {r : Source → ℝ | ∀ s : Source, 0 ≤ r s} = ⋂ s : Source, {r | 0 ≤ r s} := by ext r; simp
      rw [this]
      exact isClosed_iInter (fun s => isClosed_le continuous_const (continuous_apply s))
    have hC : IsClosed {r : Source → ℝ | r .C ≤ 24} := isClosed_le (continuous_apply Source.C) continuous_const
    have hX : IsClosed {r : Source → ℝ | r .X ≤ 12} := isClosed_le (continuous_apply Source.X) continuous_const
    have hY : IsClosed {r : Source → ℝ | r .Y ≤ 12 + δ} := isClosed_le (continuous_apply Source.Y) continuous_const
    have hK : IsClosed {r : Source → ℝ | r .K ≤ 24} := isClosed_le (continuous_apply Source.K) continuous_const
    have hXY : IsClosed {r : Source → ℝ | r .X + r .Y ≤ 24} :=
      isClosed_le ((continuous_apply Source.X).add (continuous_apply Source.Y)) continuous_const
    exact hnn.inter (hC.inter (hX.inter (hY.inter (hK.inter hXY))))
  refine closure_minimal ?_ hclosed
  rintro r ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
  have hle_of_eventually : ∀ (val B : ℝ)
      (hEv : ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, val - ε ≤ B + 1 / (n k : ℝ)), val ≤ B := by
    intro val B hEv
    by_contra hgt
    push Not at hgt
    set η := (val - B) / 3 with hη_def
    have hη : 0 < η := by linarith
    obtain ⟨K₁, hK₁⟩ := hEv η hη
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / η)
    let k := max K₁ K₂
    have hnk_ge : K₂ ≤ n k := le_trans (le_max_right _ _) (hmono.id_le k)
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hpos k)
    have hinv : 1 / (n k : ℝ) < η := by
      have h1 : 1 / η < (n k : ℝ) := lt_of_lt_of_le hK₂ (by exact_mod_cast hnk_ge)
      rw [div_lt_iff₀ hnk_pos]
      have h2 := mul_lt_mul_of_pos_left h1 hη
      field_simp [ne_of_gt hη] at h2
      linarith
    have hlb := hK₁ k (le_max_left _ _)
    linarith
  have heps_ev : ∃ K_e, ∀ k ≥ K_e, augAvgError (codes k) ≤ 1 / 2 := by
    rw [Metric.tendsto_atTop] at herr
    obtain ⟨K_e, hK_e⟩ := herr (1 / 2) (by norm_num)
    refine ⟨K_e, fun k hk => ?_⟩
    have h := hK_e k hk
    rw [Real.dist_eq, sub_zero] at h
    linarith [(abs_lt.mp h).2]
  obtain ⟨K_e, hK_e⟩ := heps_ev
  refine ⟨hnn, ?_, ?_, ?_, ?_, ?_⟩
  · apply hle_of_eventually
    intro ε hε
    obtain ⟨K_r, hK_r⟩ := hrate .C ε hε
    refine ⟨max K_e K_r, fun k hk => ?_⟩
    have he := hK_e k (le_trans (le_max_left _ _) hk)
    have hbd := (aug_finite_rate_bounds (codes k) (by linarith)).1
    have hbd' : (1 - augAvgError (codes k)) * (@Fintype.card ((codes k).M .C) ((codes k).instFinM .C) : ℝ) ≤
        (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) := by
      have hEq : (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) = (2 : ℝ) ^ (n k * 24) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hEq]; exact hbd
    let _ := (codes k).instFinM .C; let _ := (codes k).instNeM .C
    have hup := rate_le_of_mul_le_rpow (hpos k) he (by exact_mod_cast Fintype.card_pos (α := (codes k).M .C)) hbd'
    exact le_trans (hK_r k (le_trans (le_max_right _ _) hk)) hup
  · apply hle_of_eventually
    intro ε hε
    obtain ⟨K_r, hK_r⟩ := hrate .X ε hε
    refine ⟨max K_e K_r, fun k hk => ?_⟩
    have he := hK_e k (le_trans (le_max_left _ _) hk)
    have hbd := (aug_finite_rate_bounds (codes k) (by linarith)).2.1
    have hbd' : (1 - augAvgError (codes k)) * (@Fintype.card ((codes k).M .X) ((codes k).instFinM .X) : ℝ) ≤
        (2 : ℝ) ^ ((12 : ℝ) * (n k : ℝ)) := by
      have hEq : (2 : ℝ) ^ ((12 : ℝ) * (n k : ℝ)) = (2 : ℝ) ^ (n k * 12) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hEq]; exact hbd
    let _ := (codes k).instFinM .X; let _ := (codes k).instNeM .X
    have hup := rate_le_of_mul_le_rpow (hpos k) he (by exact_mod_cast Fintype.card_pos (α := (codes k).M .X)) hbd'
    exact le_trans (hK_r k (le_trans (le_max_right _ _) hk)) hup
  · apply hle_of_eventually
    intro ε hε
    obtain ⟨K_r, hK_r⟩ := hrate .Y ε hε
    refine ⟨max K_e K_r, fun k hk => ?_⟩
    have he := hK_e k (le_trans (le_max_left _ _) hk)
    have hbd := (aug_finite_rate_bounds (codes k) (by linarith)).2.2.1
    let _ := (codes k).instFinM .Y; let _ := (codes k).instNeM .Y
    have hup := rate_le_of_mul_le_rpow (hpos k) he (by exact_mod_cast Fintype.card_pos (α := (codes k).M .Y)) hbd
    exact le_trans (hK_r k (le_trans (le_max_right _ _) hk)) hup
  · apply hle_of_eventually
    intro ε hε
    obtain ⟨K_r, hK_r⟩ := hrate .K ε hε
    refine ⟨max K_e K_r, fun k hk => ?_⟩
    have he := hK_e k (le_trans (le_max_left _ _) hk)
    have hbd := (aug_finite_rate_bounds (codes k) (by linarith)).2.2.2.1
    have hbd' : (1 - augAvgError (codes k)) * (@Fintype.card ((codes k).M .K) ((codes k).instFinM .K) : ℝ) ≤
        (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) := by
      have hEq : (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) = (2 : ℝ) ^ (n k * 24) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hEq]; exact hbd
    let _ := (codes k).instFinM .K; let _ := (codes k).instNeM .K
    have hup := rate_le_of_mul_le_rpow (hpos k) he (by exact_mod_cast Fintype.card_pos (α := (codes k).M .K)) hbd'
    exact le_trans (hK_r k (le_trans (le_max_right _ _) hk)) hup
  · apply hle_of_eventually
    intro ε hε
    obtain ⟨K_X, hK_X⟩ := hrate .X (ε / 2) (by linarith)
    obtain ⟨K_Y, hK_Y⟩ := hrate .Y (ε / 2) (by linarith)
    refine ⟨max K_e (max K_X K_Y), fun k hk => ?_⟩
    have he := hK_e k (le_trans (le_max_left _ _) hk)
    have hbd := (aug_finite_rate_bounds (codes k) (by linarith)).2.2.2.2
    have hbd' : (1 - augAvgError (codes k)) *
        ((@Fintype.card ((codes k).M .X) ((codes k).instFinM .X) : ℝ) *
         (@Fintype.card ((codes k).M .Y) ((codes k).instFinM .Y) : ℝ)) ≤
        (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) := by
      have hEq : (2 : ℝ) ^ ((24 : ℝ) * (n k : ℝ)) = (2 : ℝ) ^ (n k * 24) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hEq]; exact hbd
    let _ := (codes k).instFinM .X; let _ := (codes k).instNeM .X
    let _ := (codes k).instFinM .Y; let _ := (codes k).instNeM .Y
    have hXpos : (0 : ℝ) < Fintype.card ((codes k).M .X) := by exact_mod_cast Fintype.card_pos (α := (codes k).M .X)
    have hYpos : (0 : ℝ) < Fintype.card ((codes k).M .Y) := by exact_mod_cast Fintype.card_pos (α := (codes k).M .Y)
    have hup := rate_le_of_mul_le_rpow (hpos k) he (mul_pos hXpos hYpos) hbd'
    have hlog_sum : Real.logb 2 ((Fintype.card ((codes k).M .X) : ℝ) * (Fintype.card ((codes k).M .Y) : ℝ)) / (n k : ℝ) =
        augCodeRate (n k) (codes k) .X + augCodeRate (n k) (codes k) .Y := by
      unfold augCodeRate
      rw [Nat.cast_ofNat, Real.logb_mul (ne_of_gt hXpos) (ne_of_gt hYpos), add_div]
    rw [hlog_sum] at hup
    have hlbX := hK_X k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hlbY := hK_Y k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    linarith

lemma augZero_subset_augVanishing (δ : ℝ) : AugZeroErrorRegion δ ⊆ AugVanishingErrorRegion δ := by
  apply closure_mono
  rintro r ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
  refine ⟨hnn, n, hmono, hpos, codes, ?_, hrate⟩
  have h0 : (fun k => augAvgError (codes k)) = fun _ => 0 := by
    funext k
    classical
    let _ : ∀ s, Fintype ((codes k).M s) := (codes k).instFinM
    unfold augAvgError
    have hempty : (@Finset.filter (∀ s, (codes k).M s) (augCodeError (codes k))
        (Classical.decPred _) Finset.univ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro msg _ ⟨t, ht⟩
      exact ht (hze k msg t)
    have hcard0 : ((@Finset.filter (∀ s, (codes k).M s) (augCodeError (codes k))
        (Classical.decPred _) Finset.univ).card : ℝ) = 0 := by
      rw [hempty]; simp
    rw [hcard0, zero_div]
  rw [h0]
  exact tendsto_const_nhds

theorem augVanishing_continuous_at_deletion (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ r ∈ AugVanishingErrorRegion δ, ∃ r' ∈ DelVanishingErrorRegion, ∀ s : Source, |r s - r' s| ≤ δ := by
  intro r hr
  obtain ⟨hnn, hC, hX, hY, hK, _⟩ := augVanishing_outer_bounds δ hδ r hr
  let r' : Source → ℝ := fun s => if s = .Y then min (r .Y) 12 else r s
  refine ⟨r', ?_, ?_⟩
  · rw [delVanishingErrorRegion_eq]
    intro s
    cases s <;> dsimp only [r', bVec, srcCap] <;> simp only [reduceCtorEq, ite_false, ite_true]
    · exact ⟨hnn .C, by push_cast; linarith⟩
    · exact ⟨hnn .X, by push_cast; linarith⟩
    · exact ⟨le_min (hnn .Y) (by norm_num), by exact_mod_cast min_le_right (r .Y) 12⟩
    · exact ⟨hnn .K, by push_cast; linarith⟩
  · intro s
    cases s <;> dsimp only [r'] <;> simp only [reduceCtorEq, ite_false, ite_true, sub_self, abs_zero]
    · exact hδ
    · exact hδ
    · by_cases h12 : r .Y ≤ 12
      · rw [min_eq_left h12, sub_self, abs_zero]; exact hδ
      · push Not at h12
        rw [min_eq_right (le_of_lt h12), abs_of_nonneg (by linarith)]
        linarith
    · exact hδ

theorem isGreatest_sum_delZero :
    IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' DelZeroErrorRegion) (215 / 3) := by
  rw [delZeroErrorRegion_eq]
  refine ⟨⟨fun s => match s with | .C => 24 | .X => 12 | .Y => 12 | .K => 71 / 3, ?_, ?_⟩, ?_⟩
  · refine ⟨fun s => by cases s <;> dsimp [bVec, srcCap] <;> norm_num, ?_⟩
    change F_lin _ ≤ ((167 : ℕ) : ℝ)
    rw [Nat.cast_ofNat]
    unfold F_lin; rw [sum_source]; simp [fWeight]; norm_num
  · dsimp only; rw [sum_source]; norm_num
  · rintro _ ⟨r, ⟨hrBox, hrF⟩, rfl⟩
    dsimp only; rw [sum_source]
    have hrF' : F_lin r ≤ 167 := by simpa only [Set.mem_ofPred_eq, Nat.cast_ofNat] using hrF
    unfold F_lin at hrF'; rw [sum_source] at hrF'; simp only [fWeight, Nat.cast_ofNat] at hrF'
    have hC := (hrBox .C).2; have hX := (hrBox .X).2; have hY := (hrBox .Y).2; have hK := (hrBox .K).2
    dsimp only [bVec, srcCap] at hC hX hY hK
    norm_num at hC hX hY hK
    linarith

theorem isGreatest_sum_augZero (δ : ℝ) (hδ : 0 < δ) :
    IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' AugZeroErrorRegion δ) 72 := by
  refine ⟨⟨bVec, bVec_mem_augZero δ hδ, by dsimp only; rw [sum_source]; simp [bVec, srcCap]; norm_num⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨_, hC, _, _, hK, hXY⟩ := augVanishing_outer_bounds δ (le_of_lt hδ) r (augZero_subset_augVanishing δ hr)
  dsimp only; rw [sum_source]
  linarith

theorem delZero_linf_gap :
    (∀ r ∈ DelZeroErrorRegion, ∃ s : Source, (1 / 9 : ℝ) ≤ |bVec s - r s|) ∧
    (∃ r ∈ DelZeroErrorRegion, ∀ s : Source, |bVec s - r s| = 1 / 9) := by
  rw [delZeroErrorRegion_eq]
  constructor
  · intro r ⟨hrBox, hrF⟩
    by_contra hall
    push Not at hall
    have hC := (abs_lt.mp (hall .C)).2
    have hX := (abs_lt.mp (hall .X)).2
    have hY := (abs_lt.mp (hall .Y)).2
    have hK := (abs_lt.mp (hall .K)).2
    have hF : F_lin r ≤ 167 := by simpa only [Set.mem_ofPred_eq, Nat.cast_ofNat] using hrF
    unfold F_lin at hF; rw [sum_source] at hF; simp only [fWeight, Nat.cast_ofNat] at hF
    dsimp only [bVec, srcCap] at hC hX hY hK
    norm_num at hC hX hY hK
    have _ := hrBox
    linarith
  · refine ⟨fun s => bVec s - 1 / 9, ⟨fun s => ?_, ?_⟩, fun s => ?_⟩
    · cases s <;> dsimp [bVec, srcCap] <;> norm_num
    · change F_lin _ ≤ ((167 : ℕ) : ℝ)
      rw [Nat.cast_ofNat]
      unfold F_lin; rw [sum_source]; simp [fWeight, bVec, srcCap]; norm_num
    · ring_nf; norm_num

theorem corEdgeRemoval_proof : corEdgeRemovalStmt :=
  ⟨card_augVertex, card_augEdge, card_delEdge, augEdge_layer_lt,
   fun _ _ _ h => augDirPath_le_five h, exists_augDirPath_five,
   fun _ _ _ h => delDirPath_le_four h, exists_delDirPath_four,
   delZeroErrorRegion_eq, augZeroErrorRegion_zero_eq, bVec_not_mem_delZero,
   isGreatest_sum_delZero, isGreatest_sum_augZero,
   aug_nine_bit_exists, aug_five_bit_exists, bVec_mem_augZero,
   delVanishingErrorRegion_eq, augVanishingErrorRegion_zero_eq,
   boxB_subset_augVanishing, augVanishing_outer_bounds,
   augVanishing_continuous_at_deletion,
   delZero_linf_gap.1, delZero_linf_gap.2⟩

end DirectedCoding.Network.HelperEdge
