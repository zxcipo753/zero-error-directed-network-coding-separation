module

public import DirectedCoding.Network.GraphModel
public import DirectedCoding.Network.ZeroErrorConverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DirectedCoding.Network.BinaryCodes

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel
open DirectedCoding.Network.ZeroErrorConverse

/-!
# Section 5: The Four Binary Linear Boundary Codes and Filling the Zero-Error Polytope

Constructs all four binary linear boundary codes from Table 3 of the manuscript:
- `codeC` (`n = 2`, lengths `(47, 24, 24, 48)`, `s = 0`)
- `codeX` (`n = 2`, lengths `(48, 23, 24, 48)`, `s = 0`)
- `codeY` (`n = 2`, lengths `(48, 24, 23, 48)`, `s = 0`)
- `codeK` (`n = 3`, lengths `(72, 36, 36, 71)`, `s = 1`, public parity bit `θ = Z_A + Z_B + J_1`)

Then constructs block concatenation (`prodNetworkCode`, `powNetworkCode`) and proves that
every point in `ZeroErrorPolytope` is supported at zero error, yielding
`ZeroErrorRegion = ZeroErrorPolytope`.
-/

/-! ## Bit-Vector XOR Algebra over `ZMod 2` -/

abbrev BV (k : ℕ) : Type := Fin k → ZMod 2

lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma bv_add_self {k : ℕ} (a : BV k) : a + a = 0 := by
  funext i; exact zmod2_add_self' (a i)

lemma bv_add_cancel_right {k : ℕ} (a b : BV k) : (a + b) + b = a := by
  rw [add_assoc, bv_add_self, add_zero]

lemma bv_add_cancel_left {k : ℕ} (a b : BV k) : a + (a + b) = b := by
  rw [← add_assoc, bv_add_self, zero_add]

lemma bv_add_cancel_wrap {k : ℕ} (a b : BV k) : (a + b) + a = b := by
  rw [add_comm a b, bv_add_cancel_right]

lemma zmod2_add_cancel_right (a b : ZMod 2) : (a + b) + b = a := by
  rw [add_assoc, zmod2_add_self', add_zero]

lemma zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, zmod2_add_self', zero_add]

lemma zmod2_three_cancel_mid (a b c : ZMod 2) : (a + b + c) + a + c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma zmod2_three_cancel_right (a b c : ZMod 2) : (a + b + c) + a + b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma zmod2_three_cancel_left (a b c : ZMod 2) : (a + b + c) + b + c = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma bv_three_cancel_mid {k : ℕ} (a b c : BV k) : (a + b + c) + a + c = b := by
  funext i; exact zmod2_three_cancel_mid (a i) (b i) (c i)

lemma bv_three_cancel_right {k : ℕ} (a b c : BV k) : (a + b + c) + a + b = c := by
  funext i; exact zmod2_three_cancel_right (a i) (b i) (c i)

lemma bv_three_cancel_left {k : ℕ} (a b c : BV k) : (a + b + c) + b + c = a := by
  funext i; exact zmod2_three_cancel_left (a i) (b i) (c i)

lemma card_bv (k : ℕ) : Fintype.card (BV k) = 2 ^ k := by
  simp [BV, ZMod.card]

def bvAppend {m k : ℕ} (a : BV m) (b : BV k) : BV (m + k) :=
  fun i => if h : i.val < m then a ⟨i.val, h⟩ else b ⟨i.val - m, by omega⟩

def bvSplitL {m k : ℕ} (v : BV (m + k)) : BV m :=
  fun i => v ⟨i.val, by omega⟩

def bvSplitR {m k : ℕ} (v : BV (m + k)) : BV k :=
  fun j => v ⟨m + j.val, by omega⟩

lemma bvSplitL_append {m k : ℕ} (a : BV m) (b : BV k) :
    bvSplitL (bvAppend a b) = a := by
  funext ⟨i, hi⟩
  simp [bvSplitL, bvAppend, hi]

lemma bvSplitR_append {m k : ℕ} (a : BV m) (b : BV k) :
    bvSplitR (bvAppend a b) = b := by
  funext ⟨j, hj⟩
  have hnot : ¬ (m + j < m) := by omega
  simp only [bvSplitR, bvAppend, hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

lemma bvAppend_add {m k : ℕ} (a₁ a₂ : BV m) (b₁ b₂ : BV k) :
    bvAppend a₁ b₁ + bvAppend a₂ b₂ = bvAppend (a₁ + a₂) (b₁ + b₂) := by
  funext i
  dsimp only [Pi.add_apply, bvAppend]
  split_ifs <;> rfl

def bvCast {m k : ℕ} (h : m = k) (v : BV m) : BV k :=
  fun i => v ⟨i.val, by omega⟩

lemma bvCast_symm_apply {m k : ℕ} (h : m = k) (v : BV m) :
    bvCast h.symm (bvCast h v) = v := by
  funext ⟨i, hi⟩; rfl

lemma bvCast_apply_symm {m k : ℕ} (h : m = k) (v : BV k) :
    bvCast h (bvCast h.symm v) = v := by
  funext ⟨i, hi⟩; rfl

lemma bvCast_add {m k : ℕ} (h : m = k) (u v : BV m) :
    bvCast h (u + v) = bvCast h u + bvCast h v := by
  funext i; rfl

/-! ## Parametric `s = 0` Binary Linear Code Builder (Rows `C`, `X`, `Y`) -/

structure BinZeroParams where
  n : ℕ
  zA : ℕ
  zB : ℕ
  z0 : ℕ
  p : ℕ
  q : ℕ
  hA : ℕ
  hB : ℕ
  pad : ℕ
  hpq : p + zB = q + zA
  hC_cap : zA + zB + z0 + p + q + hA + hB ≤ n * 24
  hX_cap : p + hA + hB ≤ n * 12
  hY_cap : q + hA + hB ≤ n * 12
  hK_cap : zA + zB + z0 + p + q + hA + hB + pad ≤ n * 24
  hA_cap : (p + hA + hB) + p + zB + z0 + hA ≤ n * 26
  hB_cap : (q + hA + hB) + q + zA + z0 + hB ≤ n * 24
  hU_cap : hA + hB + (p + zB) ≤ n * 12
  hV_cap : p + q + hA + hB ≤ n * 21

section BinZeroCode

variable (P : BinZeroParams)

abbrev B0C : Type := BV P.zA × BV P.zB × BV P.z0 × BV P.p × BV P.q × BV P.hA × BV P.hB
abbrev B0X : Type := BV P.p × BV P.hA × BV P.hB
abbrev B0Y : Type := BV P.q × BV P.hA × BV P.hB
abbrev B0K : Type := BV P.zA × BV P.zB × BV P.z0 × BV P.p × BV P.q × BV P.hA × BV P.hB × BV P.pad

abbrev B0A : Type := B0X P × BV P.p × BV P.zB × BV P.z0 × BV P.hA
abbrev B0B : Type := B0Y P × BV P.q × BV P.zA × BV P.z0 × BV P.hB
abbrev B0U : Type := BV P.hA × BV P.hB × BV (P.p + P.zB)
abbrev B0V : Type := BV P.p × BV P.q × BV P.hA × BV P.hB

abbrev b0Msg : Source → Type
  | .C => B0C P
  | .X => B0X P
  | .Y => B0Y P
  | .K => B0K P

abbrev b0Alp : Edge → Type
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => B0C P
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => B0X P
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => B0Y P
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => B0K P
  | .bnA | .qA_T | .qA_LA => B0A P
  | .bnB | .qB_T | .qB_LB => B0B P
  | .bnU | .qU_LA | .qU_LB => B0U P
  | .bnV | .qV_LC => B0V P
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => B0K P

lemma card_B0C : Fintype.card (B0C P) = 2 ^ (P.zA + P.zB + P.z0 + P.p + P.q + P.hA + P.hB) := by
  simp only [B0C, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0X : Fintype.card (B0X P) = 2 ^ (P.p + P.hA + P.hB) := by
  simp only [B0X, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0Y : Fintype.card (B0Y P) = 2 ^ (P.q + P.hA + P.hB) := by
  simp only [B0Y, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0K : Fintype.card (B0K P) = 2 ^ (P.zA + P.zB + P.z0 + P.p + P.q + P.hA + P.hB + P.pad) := by
  simp only [B0K, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0A : Fintype.card (B0A P) = 2 ^ ((P.p + P.hA + P.hB) + P.p + P.zB + P.z0 + P.hA) := by
  simp only [B0A, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0B : Fintype.card (B0B P) = 2 ^ ((P.q + P.hA + P.hB) + P.q + P.zA + P.z0 + P.hB) := by
  simp only [B0B, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0U : Fintype.card (B0U P) = 2 ^ (P.hA + P.hB + (P.p + P.zB)) := by
  simp only [B0U, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

lemma card_B0V : Fintype.card (B0V P) = 2 ^ (P.p + P.q + P.hA + P.hB) := by
  simp only [B0V, Fintype.card_prod, card_bv, ← pow_add]
  congr 1; omega

abbrev b0MsgFin : (s : Source) → Fintype (b0Msg P s)
  | .C => inferInstance | .X => inferInstance | .Y => inferInstance | .K => inferInstance

lemma b0MsgNe : (s : Source) → Nonempty (b0Msg P s)
  | .C => inferInstance | .X => inferInstance | .Y => inferInstance | .K => inferInstance

abbrev b0AlpFin : (e : Edge) → Fintype (b0Alp P e)
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inferInstance
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inferInstance
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inferInstance
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inferInstance
  | .bnA | .qA_T | .qA_LA => inferInstance
  | .bnB | .qB_T | .qB_LB => inferInstance
  | .bnU | .qU_LA | .qU_LB => inferInstance
  | .bnV | .qV_LC => inferInstance
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inferInstance

def b0Code : NetworkCode P.n where
  M := b0Msg P
  instFinM := b0MsgFin P
  instNeM := b0MsgNe P
  Alp := b0Alp P
  instFinAlp := b0AlpFin P
  cap_ok := fun e => by
    cases e <;> dsimp only [b0Alp, b0AlpFin, edgeCap, srcCap, bnCap]
    all_goals first
      | (rw [card_B0C]; exact Nat.pow_le_pow_right (by norm_num) P.hC_cap)
      | (rw [card_B0X]; exact Nat.pow_le_pow_right (by norm_num) P.hX_cap)
      | (rw [card_B0Y]; exact Nat.pow_le_pow_right (by norm_num) P.hY_cap)
      | (rw [card_B0K]; exact Nat.pow_le_pow_right (by norm_num) P.hK_cap)
      | (rw [card_B0A]; exact Nat.pow_le_pow_right (by norm_num) P.hA_cap)
      | (rw [card_B0B]; exact Nat.pow_le_pow_right (by norm_num) P.hB_cap)
      | (rw [card_B0U]; exact Nat.pow_le_pow_right (by norm_num) P.hU_cap)
      | (rw [card_B0V]; exact Nat.pow_le_pow_right (by norm_num) P.hV_cap)
  enc := fun e inp =>
    match e with
    | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inp
    | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inp
    | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inp
    | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inp
    | .bnA =>
        let c : B0C P := inp ⟨.sC_pA, rfl⟩
        let x : B0X P := inp ⟨.sX_pA, rfl⟩
        (x, c.2.2.2.1, c.2.1, c.2.2.1, c.2.2.2.2.2.1)
    | .bnB =>
        let c : B0C P := inp ⟨.sC_pB, rfl⟩
        let y : B0Y P := inp ⟨.sY_pB, rfl⟩
        (y, c.2.2.2.2.1, c.1, c.2.2.1, c.2.2.2.2.2.2)
    | .bnU =>
        let c : B0C P := inp ⟨.sC_pU, rfl⟩
        let x : B0X P := inp ⟨.sX_pU, rfl⟩
        let y : B0Y P := inp ⟨.sY_pU, rfl⟩
        let L := c.2.2.2.1 + x.1
        let R := c.2.2.2.2.1 + y.1
        let JA := c.2.2.2.2.2.1 + x.2.1 + y.2.1
        let JB := c.2.2.2.2.2.2 + x.2.2 + y.2.2
        (JA, JB, bvAppend L c.2.1 + bvCast P.hpq.symm (bvAppend R c.1))
    | .bnV =>
        let x : B0X P := inp ⟨.sX_pV, rfl⟩
        let y : B0Y P := inp ⟨.sY_pV, rfl⟩
        (x.1, y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
    | .bnW =>
        let c : B0C P := inp ⟨.sC_pW, rfl⟩
        let x : B0X P := inp ⟨.sX_pW, rfl⟩
        let y : B0Y P := inp ⟨.sY_pW, rfl⟩
        let k : B0K P := inp ⟨.sK_pW, rfl⟩
        let L := c.2.2.2.1 + x.1
        let R := c.2.2.2.2.1 + y.1
        let JA := c.2.2.2.2.2.1 + x.2.1 + y.2.1
        let JB := c.2.2.2.2.2.2 + x.2.2 + y.2.2
        (k.1 + c.1, k.2.1 + c.2.1, k.2.2.1 + c.2.2.1,
         k.2.2.2.1 + L, k.2.2.2.2.1 + R,
         k.2.2.2.2.2.1 + JA, k.2.2.2.2.2.2.1 + JB, k.2.2.2.2.2.2.2)
    | .qA_T | .qA_LA => inp ⟨.bnA, rfl⟩
    | .qB_T | .qB_LB => inp ⟨.bnB, rfl⟩
    | .qU_LA | .qU_LB => inp ⟨.bnU, rfl⟩
    | .qV_LC => inp ⟨.bnV, rfl⟩
    | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inp ⟨.bnW, rfl⟩
  dec := fun t inp =>
    match t with
    | .T =>
        let a : B0A P := inp ⟨.qA_T, rfl⟩
        let b : B0B P := inp ⟨.qB_T, rfl⟩
        ((b.2.2.1, a.2.2.1, a.2.2.2.1, a.2.1, b.2.1, a.2.2.2.2, b.2.2.2.2), a.1, b.1)
    | .T_X =>
        let w : B0K P := inp ⟨.qW_TX, rfl⟩
        let c : B0C P := inp ⟨.sC_TX, rfl⟩
        let y : B0Y P := inp ⟨.sY_TX, rfl⟩
        let k : B0K P := inp ⟨.sK_TX, rfl⟩
        let L := w.2.2.2.1 + k.2.2.2.1
        let JA := w.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.2.1
        (L + c.2.2.2.1, JA + c.2.2.2.2.2.1 + y.2.1, JB + c.2.2.2.2.2.2 + y.2.2)
    | .T_Y =>
        let w : B0K P := inp ⟨.qW_TY, rfl⟩
        let c : B0C P := inp ⟨.sC_TY, rfl⟩
        let x : B0X P := inp ⟨.sX_TY, rfl⟩
        let k : B0K P := inp ⟨.sK_TY, rfl⟩
        let R := w.2.2.2.2.1 + k.2.2.2.2.1
        let JA := w.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.2.1
        (R + c.2.2.2.2.1, JA + c.2.2.2.2.2.1 + x.2.1, JB + c.2.2.2.2.2.2 + x.2.2)
    | .T_C =>
        let w : B0K P := inp ⟨.qW_TC, rfl⟩
        let x : B0X P := inp ⟨.sX_TC, rfl⟩
        let y : B0Y P := inp ⟨.sY_TC, rfl⟩
        let k : B0K P := inp ⟨.sK_TC, rfl⟩
        let zA := w.1 + k.1
        let zB := w.2.1 + k.2.1
        let z0 := w.2.2.1 + k.2.2.1
        let L := w.2.2.2.1 + k.2.2.2.1
        let R := w.2.2.2.2.1 + k.2.2.2.2.1
        let JA := w.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.2.1
        (zA, zB, z0, L + x.1, R + y.1, JA + x.2.1 + y.2.1, JB + x.2.2 + y.2.2)
    | .L_A =>
        let w : B0K P := inp ⟨.qW_LA, rfl⟩
        let a : B0A P := inp ⟨.qA_LA, rfl⟩
        let u : B0U P := inp ⟨.qU_LA, rfl⟩
        let L := a.2.1 + a.1.1
        let zB := a.2.2.1
        let z0 := a.2.2.2.1
        let RZ := bvCast P.hpq (u.2.2 + bvAppend L zB)
        let R := bvSplitL RZ
        let zA := bvSplitR RZ
        (w.1 + zA, w.2.1 + zB, w.2.2.1 + z0, w.2.2.2.1 + L, w.2.2.2.2.1 + R,
         w.2.2.2.2.2.1 + u.1, w.2.2.2.2.2.2.1 + u.2.1, w.2.2.2.2.2.2.2)
    | .L_B =>
        let w : B0K P := inp ⟨.qW_LB, rfl⟩
        let b : B0B P := inp ⟨.qB_LB, rfl⟩
        let u : B0U P := inp ⟨.qU_LB, rfl⟩
        let R := b.2.1 + b.1.1
        let zA := b.2.2.1
        let z0 := b.2.2.2.1
        let LZ := u.2.2 + bvCast P.hpq.symm (bvAppend R zA)
        let L := bvSplitL LZ
        let zB := bvSplitR LZ
        (w.1 + zA, w.2.1 + zB, w.2.2.1 + z0, w.2.2.2.1 + L, w.2.2.2.2.1 + R,
         w.2.2.2.2.2.1 + u.1, w.2.2.2.2.2.2.1 + u.2.1, w.2.2.2.2.2.2.2)
    | .L_C =>
        let w : B0K P := inp ⟨.qW_LC, rfl⟩
        let c : B0C P := inp ⟨.sC_LC, rfl⟩
        let v : B0V P := inp ⟨.qV_LC, rfl⟩
        let L := c.2.2.2.1 + v.1
        let R := c.2.2.2.2.1 + v.2.1
        let JA := c.2.2.2.2.2.1 + v.2.2.1
        let JB := c.2.2.2.2.2.2 + v.2.2.2
        (w.1 + c.1, w.2.1 + c.2.1, w.2.2.1 + c.2.2.1, w.2.2.2.1 + L, w.2.2.2.2.1 + R,
         w.2.2.2.2.2.1 + JA, w.2.2.2.2.2.2.1 + JB, w.2.2.2.2.2.2.2)

lemma b0Code_isZeroError : IsZeroError (b0Code P) := by
  intro msg ⟨t, ht⟩
  apply ht
  cases t
  · -- T
    rfl
  · -- T_X
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [bv_add_cancel_wrap, bv_add_cancel_wrap]
    · rw [bv_add_cancel_wrap, bv_three_cancel_mid]
    · rw [bv_add_cancel_wrap, bv_three_cancel_mid]
  · -- T_Y
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [bv_add_cancel_wrap, bv_add_cancel_wrap]
    · rw [bv_add_cancel_wrap, bv_three_cancel_right]
    · rw [bv_add_cancel_wrap, bv_three_cancel_right]
  · -- T_C
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    refine Prod.ext (by dsimp only; rw [bv_add_cancel_wrap])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_add_cancel_right])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_add_cancel_right])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_three_cancel_left])
                (by dsimp only; rw [bv_add_cancel_wrap, bv_three_cancel_left]))))))
  · -- L_A
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    have hRZ : bvCast P.hpq ((bvAppend (cP + xP) zB + bvCast P.hpq.symm (bvAppend (cQ + yQ) zA)) +
        bvAppend (cP + xP) zB) = bvAppend (cQ + yQ) zA := by
      rw [bv_add_cancel_wrap, bvCast_apply_symm]
    rw [hRZ, bvSplitL_append, bvSplitR_append]
    simp only [bv_add_cancel_right]
    rfl
  · -- L_B
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    have hLZ : (bvAppend (cP + xP) zB + bvCast P.hpq.symm (bvAppend (cQ + yQ) zA)) +
        bvCast P.hpq.symm (bvAppend (cQ + yQ) zA) = bvAppend (cP + xP) zB :=
      bv_add_cancel_right _ _
    rw [hLZ, bvSplitL_append, bvSplitR_append]
    simp only [bv_add_cancel_right]
    rfl
  · -- L_C
    dsimp only [evalSink, evalEdge, evalBn, b0Code, trueDemand]
    rcases msg .X with ⟨xP, xHA, xHB⟩
    rcases msg .Y with ⟨yQ, yHA, yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cHA, cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    dsimp only
    rw [← add_assoc cHA xHA yHA, ← add_assoc cHB xHB yHB]
    simp only [bv_add_cancel_right]
    rfl

end BinZeroCode

/-! ## Concrete Parameters for Rows `C`, `X`, `Y` -/

def paramsC : BinZeroParams where
  n := 2; zA := 0; zB := 0; z0 := 5; p := 18; q := 18; hA := 5; hB := 1; pad := 1
  hpq := rfl
  hC_cap := by omega
  hX_cap := by omega
  hY_cap := by omega
  hK_cap := by omega
  hA_cap := by omega
  hB_cap := by omega
  hU_cap := by omega
  hV_cap := by omega

def paramsX : BinZeroParams where
  n := 2; zA := 0; zB := 1; z0 := 5; p := 18; q := 19; hA := 5; hB := 0; pad := 0
  hpq := rfl
  hC_cap := by omega
  hX_cap := by omega
  hY_cap := by omega
  hK_cap := by omega
  hA_cap := by omega
  hB_cap := by omega
  hU_cap := by omega
  hV_cap := by omega

def paramsY : BinZeroParams where
  n := 2; zA := 1; zB := 0; z0 := 5; p := 19; q := 18; hA := 4; hB := 1; pad := 0
  hpq := rfl
  hC_cap := by omega
  hX_cap := by omega
  hY_cap := by omega
  hK_cap := by omega
  hA_cap := by omega
  hB_cap := by omega
  hU_cap := by omega
  hV_cap := by omega

def codeC : NetworkCode 2 := b0Code paramsC
def codeX : NetworkCode 2 := b0Code paramsX
def codeY : NetworkCode 2 := b0Code paramsY

lemma codeC_isZeroError : IsZeroError codeC := b0Code_isZeroError paramsC
lemma codeX_isZeroError : IsZeroError codeX := b0Code_isZeroError paramsX
lemma codeY_isZeroError : IsZeroError codeY := b0Code_isZeroError paramsY

lemma codeC_cards :
    @Fintype.card (codeC.M .C) (codeC.instFinM .C) = 2 ^ 47 ∧
    @Fintype.card (codeC.M .X) (codeC.instFinM .X) = 2 ^ 24 ∧
    @Fintype.card (codeC.M .Y) (codeC.instFinM .Y) = 2 ^ 24 ∧
    @Fintype.card (codeC.M .K) (codeC.instFinM .K) = 2 ^ 48 := by
  exact ⟨card_B0C paramsC, card_B0X paramsC, card_B0Y paramsC, card_B0K paramsC⟩

lemma codeX_cards :
    @Fintype.card (codeX.M .C) (codeX.instFinM .C) = 2 ^ 48 ∧
    @Fintype.card (codeX.M .X) (codeX.instFinM .X) = 2 ^ 23 ∧
    @Fintype.card (codeX.M .Y) (codeX.instFinM .Y) = 2 ^ 24 ∧
    @Fintype.card (codeX.M .K) (codeX.instFinM .K) = 2 ^ 48 := by
  exact ⟨card_B0C paramsX, card_B0X paramsX, card_B0Y paramsX, card_B0K paramsX⟩

lemma codeY_cards :
    @Fintype.card (codeY.M .C) (codeY.instFinM .C) = 2 ^ 48 ∧
    @Fintype.card (codeY.M .X) (codeY.instFinM .X) = 2 ^ 24 ∧
    @Fintype.card (codeY.M .Y) (codeY.instFinM .Y) = 2 ^ 23 ∧
    @Fintype.card (codeY.M .K) (codeY.instFinM .K) = 2 ^ 48 := by
  exact ⟨card_B0C paramsY, card_B0X paramsY, card_B0Y paramsY, card_B0K paramsY⟩

/-! ## Concrete `s = 1` Binary Linear Code `codeK` (`n = 3`, `(72, 36, 36, 71)`) -/

abbrev B1C : Type := ZMod 2 × ZMod 2 × BV 6 × BV 28 × BV 28 × ZMod 2 × BV 6 × BV 1
abbrev B1X : Type := BV 28 × ZMod 2 × BV 6 × BV 1
abbrev B1Y : Type := BV 28 × ZMod 2 × BV 6 × BV 1
abbrev B1K : Type := ZMod 2 × ZMod 2 × BV 6 × BV 28 × BV 28 × BV 6 × BV 1

abbrev B1A : Type := B1X × BV 28 × ZMod 2 × BV 6 × ZMod 2 × BV 6
abbrev B1B : Type := B1Y × BV 28 × ZMod 2 × BV 6 × BV 1
abbrev B1U : Type := ZMod 2 × BV 6 × BV 1 × BV 28
abbrev B1V : Type := BV 28 × BV 28 × BV 6 × BV 1
abbrev B1W : Type := ZMod 2 × B1K

abbrev b1Msg : Source → Type
  | .C => B1C
  | .X => B1X
  | .Y => B1Y
  | .K => B1K

abbrev b1Alp : Edge → Type
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => B1C
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => B1X
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => B1Y
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => B1K
  | .bnA | .qA_T | .qA_LA => B1A
  | .bnB | .qB_T | .qB_LB => B1B
  | .bnU | .qU_LA | .qU_LB => B1U
  | .bnV | .qV_LC => B1V
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => B1W

lemma card_B1C : Fintype.card B1C = 2 ^ 72 := by
  simp only [B1C, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1X : Fintype.card B1X = 2 ^ 36 := by
  simp only [B1X, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1Y : Fintype.card B1Y = 2 ^ 36 := by
  simp only [B1Y, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1K : Fintype.card B1K = 2 ^ 71 := by
  simp only [B1K, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1A : Fintype.card B1A = 2 ^ 78 := by
  simp only [B1A, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1B : Fintype.card B1B = 2 ^ 72 := by
  simp only [B1B, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1U : Fintype.card B1U = 2 ^ 36 := by
  simp only [B1U, Fintype.card_prod, ZMod.card, card_bv]; norm_num

lemma card_B1V : Fintype.card B1V = 2 ^ 63 := by
  simp only [B1V, Fintype.card_prod, card_bv]; norm_num

lemma card_B1W : Fintype.card B1W = 2 ^ 72 := by
  simp only [B1W, Fintype.card_prod, ZMod.card, card_bv]; norm_num

abbrev b1MsgFin : (s : Source) → Fintype (b1Msg s)
  | .C => inferInstance | .X => inferInstance | .Y => inferInstance | .K => inferInstance

lemma b1MsgNe : (s : Source) → Nonempty (b1Msg s)
  | .C => inferInstance | .X => inferInstance | .Y => inferInstance | .K => inferInstance

abbrev b1AlpFin : (e : Edge) → Fintype (b1Alp e)
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inferInstance
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inferInstance
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inferInstance
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inferInstance
  | .bnA | .qA_T | .qA_LA => inferInstance
  | .bnB | .qB_T | .qB_LB => inferInstance
  | .bnU | .qU_LA | .qU_LB => inferInstance
  | .bnV | .qV_LC => inferInstance
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inferInstance

def codeK : NetworkCode 3 where
  M := b1Msg
  instFinM := b1MsgFin
  instNeM := b1MsgNe
  Alp := b1Alp
  instFinAlp := b1AlpFin
  cap_ok := fun e => by
    cases e <;> dsimp only [b1Alp, b1AlpFin, edgeCap, srcCap, bnCap]
    all_goals simp only [card_B1C, card_B1X, card_B1K, card_B1A, card_B1B,
      card_B1U, card_B1V, card_B1W]
    all_goals exact Nat.pow_le_pow_right (by norm_num) (by omega)
  enc := fun e inp =>
    match e with
    | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inp
    | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inp
    | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inp
    | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inp
    | .bnA =>
        let c : B1C := inp ⟨.sC_pA, rfl⟩
        let x : B1X := inp ⟨.sX_pA, rfl⟩
        (x, c.2.2.2.1, c.2.1, c.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1)
    | .bnB =>
        let c : B1C := inp ⟨.sC_pB, rfl⟩
        let y : B1Y := inp ⟨.sY_pB, rfl⟩
        (y, c.2.2.2.2.1, c.1, c.2.2.1, c.2.2.2.2.2.2.2)
    | .bnU =>
        let c : B1C := inp ⟨.sC_pU, rfl⟩
        let x : B1X := inp ⟨.sX_pU, rfl⟩
        let y : B1Y := inp ⟨.sY_pU, rfl⟩
        let L := c.2.2.2.1 + x.1
        let R := c.2.2.2.2.1 + y.1
        let J1 := c.2.2.2.2.2.1 + x.2.1 + y.2.1
        let JA' := c.2.2.2.2.2.2.1 + x.2.2.1 + y.2.2.1
        let JB := c.2.2.2.2.2.2.2 + x.2.2.2 + y.2.2.2
        (J1, JA', JB, L + R)
    | .bnV =>
        let x : B1X := inp ⟨.sX_pV, rfl⟩
        let y : B1Y := inp ⟨.sY_pV, rfl⟩
        (x.1, y.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
    | .bnW =>
        let c : B1C := inp ⟨.sC_pW, rfl⟩
        let x : B1X := inp ⟨.sX_pW, rfl⟩
        let y : B1Y := inp ⟨.sY_pW, rfl⟩
        let k : B1K := inp ⟨.sK_pW, rfl⟩
        let L := c.2.2.2.1 + x.1
        let R := c.2.2.2.2.1 + y.1
        let J1 := c.2.2.2.2.2.1 + x.2.1 + y.2.1
        let JA' := c.2.2.2.2.2.2.1 + x.2.2.1 + y.2.2.1
        let JB := c.2.2.2.2.2.2.2 + x.2.2.2 + y.2.2.2
        let θ := c.1 + c.2.1 + J1
        (θ, (k.1 + c.1, k.2.1 + c.2.1, k.2.2.1 + c.2.2.1,
             k.2.2.2.1 + L, k.2.2.2.2.1 + R,
             k.2.2.2.2.2.1 + JA', k.2.2.2.2.2.2 + JB))
    | .qA_T | .qA_LA => inp ⟨.bnA, rfl⟩
    | .qB_T | .qB_LB => inp ⟨.bnB, rfl⟩
    | .qU_LA | .qU_LB => inp ⟨.bnU, rfl⟩
    | .qV_LC => inp ⟨.bnV, rfl⟩
    | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inp ⟨.bnW, rfl⟩
  dec := fun t inp =>
    match t with
    | .T =>
        let a : B1A := inp ⟨.qA_T, rfl⟩
        let b : B1B := inp ⟨.qB_T, rfl⟩
        ((b.2.2.1, a.2.2.1, a.2.2.2.1, a.2.1, b.2.1, a.2.2.2.2.1, a.2.2.2.2.2, b.2.2.2.2),
         a.1, b.1)
    | .T_X =>
        let w : B1W := inp ⟨.qW_TX, rfl⟩
        let c : B1C := inp ⟨.sC_TX, rfl⟩
        let y : B1Y := inp ⟨.sY_TX, rfl⟩
        let k : B1K := inp ⟨.sK_TX, rfl⟩
        let L := w.2.2.2.2.1 + k.2.2.2.1
        let J1 := w.1 + c.1 + c.2.1
        let JA' := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.2 + k.2.2.2.2.2.2
        (L + c.2.2.2.1, J1 + c.2.2.2.2.2.1 + y.2.1,
         JA' + c.2.2.2.2.2.2.1 + y.2.2.1, JB + c.2.2.2.2.2.2.2 + y.2.2.2)
    | .T_Y =>
        let w : B1W := inp ⟨.qW_TY, rfl⟩
        let c : B1C := inp ⟨.sC_TY, rfl⟩
        let x : B1X := inp ⟨.sX_TY, rfl⟩
        let k : B1K := inp ⟨.sK_TY, rfl⟩
        let R := w.2.2.2.2.2.1 + k.2.2.2.2.1
        let J1 := w.1 + c.1 + c.2.1
        let JA' := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.2 + k.2.2.2.2.2.2
        (R + c.2.2.2.2.1, J1 + c.2.2.2.2.2.1 + x.2.1,
         JA' + c.2.2.2.2.2.2.1 + x.2.2.1, JB + c.2.2.2.2.2.2.2 + x.2.2.2)
    | .T_C =>
        let w : B1W := inp ⟨.qW_TC, rfl⟩
        let x : B1X := inp ⟨.sX_TC, rfl⟩
        let y : B1Y := inp ⟨.sY_TC, rfl⟩
        let k : B1K := inp ⟨.sK_TC, rfl⟩
        let zA := w.2.1 + k.1
        let zB := w.2.2.1 + k.2.1
        let z0 := w.2.2.2.1 + k.2.2.1
        let L := w.2.2.2.2.1 + k.2.2.2.1
        let R := w.2.2.2.2.2.1 + k.2.2.2.2.1
        let J1 := w.1 + zA + zB
        let JA' := w.2.2.2.2.2.2.1 + k.2.2.2.2.2.1
        let JB := w.2.2.2.2.2.2.2 + k.2.2.2.2.2.2
        (zA, zB, z0, L + x.1, R + y.1, J1 + x.2.1 + y.2.1,
         JA' + x.2.2.1 + y.2.2.1, JB + x.2.2.2 + y.2.2.2)
    | .L_A =>
        let w : B1W := inp ⟨.qW_LA, rfl⟩
        let a : B1A := inp ⟨.qA_LA, rfl⟩
        let u : B1U := inp ⟨.qU_LA, rfl⟩
        let L := a.2.1 + a.1.1
        let R := u.2.2.2 + L
        let zB := a.2.2.1
        let z0 := a.2.2.2.1
        let zA := w.1 + zB + u.1
        (w.2.1 + zA, w.2.2.1 + zB, w.2.2.2.1 + z0, w.2.2.2.2.1 + L, w.2.2.2.2.2.1 + R,
         w.2.2.2.2.2.2.1 + u.2.1, w.2.2.2.2.2.2.2 + u.2.2.1)
    | .L_B =>
        let w : B1W := inp ⟨.qW_LB, rfl⟩
        let b : B1B := inp ⟨.qB_LB, rfl⟩
        let u : B1U := inp ⟨.qU_LB, rfl⟩
        let R := b.2.1 + b.1.1
        let L := u.2.2.2 + R
        let zA := b.2.2.1
        let z0 := b.2.2.2.1
        let zB := w.1 + zA + u.1
        (w.2.1 + zA, w.2.2.1 + zB, w.2.2.2.1 + z0, w.2.2.2.2.1 + L, w.2.2.2.2.2.1 + R,
         w.2.2.2.2.2.2.1 + u.2.1, w.2.2.2.2.2.2.2 + u.2.2.1)
    | .L_C =>
        let w : B1W := inp ⟨.qW_LC, rfl⟩
        let c : B1C := inp ⟨.sC_LC, rfl⟩
        let v : B1V := inp ⟨.qV_LC, rfl⟩
        let L := c.2.2.2.1 + v.1
        let R := c.2.2.2.2.1 + v.2.1
        let JA' := c.2.2.2.2.2.2.1 + v.2.2.1
        let JB := c.2.2.2.2.2.2.2 + v.2.2.2
        (w.2.1 + c.1, w.2.2.1 + c.2.1, w.2.2.2.1 + c.2.2.1, w.2.2.2.2.1 + L,
         w.2.2.2.2.2.1 + R, w.2.2.2.2.2.2.1 + JA', w.2.2.2.2.2.2.2 + JB)

lemma codeK_isZeroError : IsZeroError codeK := by
  intro msg ⟨t, ht⟩
  apply ht
  cases t
  · rfl
  · -- T_X
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [bv_add_cancel_wrap, bv_add_cancel_wrap]
    · rw [zmod2_three_cancel_right, zmod2_three_cancel_mid]
    · rw [bv_add_cancel_wrap, bv_three_cancel_mid]
    · rw [bv_add_cancel_wrap, bv_three_cancel_mid]
  · -- T_Y
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
    · rw [bv_add_cancel_wrap, bv_add_cancel_wrap]
    · rw [zmod2_three_cancel_right, zmod2_three_cancel_right]
    · rw [bv_add_cancel_wrap, bv_three_cancel_right]
    · rw [bv_add_cancel_wrap, bv_three_cancel_right]
  · -- T_C
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    have hzA : k1 + zA + k1 = zA := by rw [add_comm k1, zmod2_add_cancel_right]
    have hzB : k2 + zB + k2 = zB := by rw [add_comm k2, zmod2_add_cancel_right]
    refine Prod.ext (by dsimp only; exact hzA) (Prod.ext (by dsimp only; exact hzB)
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_add_cancel_right])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_add_cancel_right])
      (Prod.ext (by dsimp only; rw [hzA, hzB, zmod2_three_cancel_right, zmod2_three_cancel_left])
      (Prod.ext (by dsimp only; rw [bv_add_cancel_wrap, bv_three_cancel_left])
                (by dsimp only; rw [bv_add_cancel_wrap, bv_three_cancel_left])))))))
  · -- L_A
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    rw [zmod2_three_cancel_left, bv_add_cancel_wrap]
    simp only [zmod2_add_cancel_right, bv_add_cancel_right]
    rfl
  · -- L_B
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    rw [zmod2_three_cancel_mid, bv_add_cancel_right]
    simp only [zmod2_add_cancel_right, bv_add_cancel_right]
    rfl
  · -- L_C
    dsimp only [evalSink, evalEdge, evalBn, codeK, trueDemand]
    rcases msg .X with ⟨xP, xH1, xHA', xHB⟩
    rcases msg .Y with ⟨yQ, yH1, yHA', yHB⟩
    rcases msg .C with ⟨zA, zB, z0, cP, cQ, cH1, cHA', cHB⟩
    rcases msg .K with ⟨k1, k2, k3, k4, k5, k6, k7⟩
    dsimp only
    rw [← add_assoc cHA' xHA' yHA', ← add_assoc cHB xHB yHB]
    simp only [zmod2_add_cancel_right, bv_add_cancel_right]
    rfl

lemma codeK_cards :
    @Fintype.card (codeK.M .C) (codeK.instFinM .C) = 2 ^ 72 ∧
    @Fintype.card (codeK.M .X) (codeK.instFinM .X) = 2 ^ 36 ∧
    @Fintype.card (codeK.M .Y) (codeK.instFinM .Y) = 2 ^ 36 ∧
    @Fintype.card (codeK.M .K) (codeK.instFinM .K) = 2 ^ 71 :=
  ⟨card_B1C, card_B1X, card_B1Y, card_B1K⟩

/-! ## Block Concatenation (`prodNetworkCode`, `powNetworkCode`) -/

def projInputFst {M₁ M₂ : Source → Type} {A₁ A₂ : Edge → Type} :
    ∀ v : Vertex, VertexInput (fun s => M₁ s × M₂ s) (fun e => A₁ e × A₂ e) v →
      VertexInput M₁ A₁ v
  | .src _, m => m.1
  | .pNode _, f => fun e => (f e).1
  | .qNode _, f => fun e => (f e).1
  | .sink _, f => fun e => (f e).1

def projInputSnd {M₁ M₂ : Source → Type} {A₁ A₂ : Edge → Type} :
    ∀ v : Vertex, VertexInput (fun s => M₁ s × M₂ s) (fun e => A₁ e × A₂ e) v →
      VertexInput M₂ A₂ v
  | .src _, m => m.2
  | .pNode _, f => fun e => (f e).2
  | .qNode _, f => fun e => (f e).2
  | .sink _, f => fun e => (f e).2

def pairDemand {M₁ M₂ : Source → Type} :
    ∀ t : Sink, SinkDemand M₁ t → SinkDemand M₂ t → SinkDemand (fun s => M₁ s × M₂ s) t
  | .T, (c₁, x₁, y₁), (c₂, x₂, y₂) => ((c₁, c₂), (x₁, x₂), (y₁, y₂))
  | .T_X, x₁, x₂ => (x₁, x₂)
  | .T_Y, y₁, y₂ => (y₁, y₂)
  | .T_C, c₁, c₂ => (c₁, c₂)
  | .L_A, k₁, k₂ => (k₁, k₂)
  | .L_B, k₁, k₂ => (k₁, k₂)
  | .L_C, k₁, k₂ => (k₁, k₂)

def prodNetworkCode {n₁ n₂ : ℕ} (c₁ : NetworkCode n₁) (c₂ : NetworkCode n₂) :
    NetworkCode (n₁ + n₂) where
  M := fun s => c₁.M s × c₂.M s
  instFinM := fun s => @instFintypeProd _ _ (c₁.instFinM s) (c₂.instFinM s)
  instNeM := fun s => @instNonemptyProd _ _ (c₁.instNeM s) (c₂.instNeM s)
  Alp := fun e => c₁.Alp e × c₂.Alp e
  instFinAlp := fun e => @instFintypeProd _ _ (c₁.instFinAlp e) (c₂.instFinAlp e)
  cap_ok := fun e => by
    let _ := c₁.instFinAlp e
    let _ := c₂.instFinAlp e
    rw [Fintype.card_prod, add_mul, pow_add]
    exact Nat.mul_le_mul (c₁.cap_ok e) (c₂.cap_ok e)
  enc := fun e inp => (c₁.enc e (projInputFst (edgeSrc e) inp), c₂.enc e (projInputSnd (edgeSrc e) inp))
  dec := fun t inp =>
    pairDemand t (c₁.dec t (projInputFst (.sink t) inp)) (c₂.dec t (projInputSnd (.sink t) inp))

lemma evalBn_prod {n₁ n₂ : ℕ} (c₁ : NetworkCode n₁) (c₂ : NetworkCode n₂)
    (msg : ∀ s, c₁.M s × c₂.M s) (E : Bottleneck) :
    evalBn (prodNetworkCode c₁ c₂) msg E =
      (evalBn c₁ (fun s => (msg s).1) E, evalBn c₂ (fun s => (msg s).2) E) := by
  cases E <;>
  · dsimp only [evalBn, prodNetworkCode, projInputFst, projInputSnd]
    refine Prod.ext ?_ ?_ <;> (dsimp only; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he' <;> rfl)

lemma evalEdge_prod {n₁ n₂ : ℕ} (c₁ : NetworkCode n₁) (c₂ : NetworkCode n₂)
    (msg : ∀ s, c₁.M s × c₂.M s) (e : Edge) :
    evalEdge (prodNetworkCode c₁ c₂) msg e =
      (evalEdge c₁ (fun s => (msg s).1) e, evalEdge c₂ (fun s => (msg s).2) e) := by
  cases e <;> dsimp only [evalEdge]
  all_goals first
    | rfl
    | exact evalBn_prod c₁ c₂ msg _
    | (dsimp only [prodNetworkCode, projInputFst, projInputSnd]
       refine Prod.ext ?_ ?_ <;>
       · dsimp only; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'
         first
           | exact congrArg Prod.fst (evalBn_prod c₁ c₂ msg _)
           | exact congrArg Prod.snd (evalBn_prod c₁ c₂ msg _))

lemma prodNetworkCode_isZeroError {n₁ n₂ : ℕ} {c₁ : NetworkCode n₁} {c₂ : NetworkCode n₂}
    (h₁ : IsZeroError c₁) (h₂ : IsZeroError c₂) :
    IsZeroError (prodNetworkCode c₁ c₂) := by
  intro msg ⟨t, ht⟩
  apply ht
  have ht1 : evalSink c₁ t (fun s => (msg s).1) = trueDemand (fun s => (msg s).1) t := by
    by_contra hne; exact h₁ (fun s => (msg s).1) ⟨t, hne⟩
  have ht2 : evalSink c₂ t (fun s => (msg s).2) = trueDemand (fun s => (msg s).2) t := by
    by_contra hne; exact h₂ (fun s => (msg s).2) ⟨t, hne⟩
  have hEq : evalSink (prodNetworkCode c₁ c₂) t msg =
      pairDemand t (evalSink c₁ t (fun s => (msg s).1)) (evalSink c₂ t (fun s => (msg s).2)) := by
    dsimp only [evalSink, prodNetworkCode, projInputFst, projInputSnd]
    congr 1
    · congr 1; funext ⟨e, he⟩; exact congrArg Prod.fst (evalEdge_prod c₁ c₂ msg e)
    · congr 1; funext ⟨e, he⟩; exact congrArg Prod.snd (evalEdge_prod c₁ c₂ msg e)
  rw [hEq, ht1, ht2]
  cases t <;> rfl

def projInputIdx {k : ℕ} {M : Source → Type} {A : Edge → Type} (j : Fin k) :
    ∀ v : Vertex, VertexInput (fun s => Fin k → M s) (fun e => Fin k → A e) v →
      VertexInput M A v
  | .src _, m => m j
  | .pNode _, f => fun e => f e j
  | .qNode _, f => fun e => f e j
  | .sink _, f => fun e => f e j

def piDemand {k : ℕ} {M : Source → Type} :
    ∀ t : Sink, (Fin k → SinkDemand M t) → SinkDemand (fun s => Fin k → M s) t
  | .T, f => (fun j => (f j).1, fun j => (f j).2.1, fun j => (f j).2.2)
  | .T_X, f => f
  | .T_Y, f => f
  | .T_C, f => f
  | .L_A, f => f
  | .L_B, f => f
  | .L_C, f => f

def powNetworkCode (k : ℕ) {n : ℕ} (c : NetworkCode n) : NetworkCode (k * n) where
  M := fun s => Fin k → c.M s
  instFinM := fun s =>
    letI := c.instFinM s
    inferInstance
  instNeM := fun s => ⟨fun _ => Classical.choice (c.instNeM s)⟩
  Alp := fun e => Fin k → c.Alp e
  instFinAlp := fun e =>
    letI := c.instFinAlp e
    inferInstance
  cap_ok := fun e => by
    let _ := c.instFinAlp e
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (Fintype.card (c.Alp e)) ^ k
        ≤ (2 ^ (n * edgeCap e)) ^ k := Nat.pow_le_pow_left (c.cap_ok e) k
      _ = 2 ^ (n * edgeCap e * k) := (pow_mul 2 (n * edgeCap e) k).symm
      _ = 2 ^ (k * n * edgeCap e) := by ring_nf
  enc := fun e inp j => c.enc e (projInputIdx j (edgeSrc e) inp)
  dec := fun t inp => piDemand t (fun j => c.dec t (projInputIdx j (.sink t) inp))

lemma evalBn_pow (k : ℕ) {n : ℕ} (c : NetworkCode n)
    (msg : ∀ s, Fin k → c.M s) (E : Bottleneck) (j : Fin k) :
    evalBn (powNetworkCode k c) msg E j = evalBn c (fun s => msg s j) E := by
  cases E <;>
  · dsimp only [evalBn, powNetworkCode, projInputIdx]
    congr 1; funext ⟨e', he'⟩; cases e' <;> cases he' <;> rfl

lemma evalEdge_pow (k : ℕ) {n : ℕ} (c : NetworkCode n)
    (msg : ∀ s, Fin k → c.M s) (e : Edge) (j : Fin k) :
    evalEdge (powNetworkCode k c) msg e j = evalEdge c (fun s => msg s j) e := by
  cases e <;> dsimp only [evalEdge]
  all_goals first
    | rfl
    | exact evalBn_pow k c msg _ j
    | (dsimp only [powNetworkCode, projInputIdx]
       congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'
       exact evalBn_pow k c msg _ j)

lemma powNetworkCode_isZeroError (k : ℕ) {n : ℕ} {c : NetworkCode n} (h : IsZeroError c) :
    IsZeroError (powNetworkCode k c) := by
  intro msg ⟨t, ht⟩
  apply ht
  have hj : ∀ j : Fin k, evalSink c t (fun s => msg s j) = trueDemand (fun s => msg s j) t := by
    intro j; by_contra hne; exact h (fun s => msg s j) ⟨t, hne⟩
  have hEq : evalSink (powNetworkCode k c) t msg =
      piDemand t (fun j => evalSink c t (fun s => msg s j)) := by
    dsimp only [evalSink, powNetworkCode, projInputIdx]
    congr 1; funext j; congr 1; funext ⟨e, he⟩; exact evalEdge_pow k c msg e j
  rw [hEq]
  have hfun : (fun j => evalSink c t (fun s => msg s j)) =
      (fun j => trueDemand (fun s => msg s j) t) := funext hj
  rw [hfun]
  cases t <;> rfl

/-! ## Multi-Boundary Combination & Filling `ZeroErrorPolytope` -/

def multiBoundaryCode (aC aX aY aK : ℕ) :
    NetworkCode (aC * 2 + aX * 2 + aY * 2 + aK * 3) :=
  prodNetworkCode
    (prodNetworkCode
      (prodNetworkCode (powNetworkCode aC codeC) (powNetworkCode aX codeX))
      (powNetworkCode aY codeY))
    (powNetworkCode aK codeK)

lemma multiBoundaryCode_isZeroError (aC aX aY aK : ℕ) :
    IsZeroError (multiBoundaryCode aC aX aY aK) :=
  prodNetworkCode_isZeroError
    (prodNetworkCode_isZeroError
      (prodNetworkCode_isZeroError
        (powNetworkCode_isZeroError aC codeC_isZeroError)
        (powNetworkCode_isZeroError aX codeX_isZeroError))
      (powNetworkCode_isZeroError aY codeY_isZeroError))
    (powNetworkCode_isZeroError aK codeK_isZeroError)

lemma multiBoundaryCode_card_C (aC aX aY aK : ℕ) :
    @Fintype.card ((multiBoundaryCode aC aX aY aK).M .C)
      ((multiBoundaryCode aC aX aY aK).instFinM .C) =
      2 ^ ((aC * 2 + aX * 2 + aY * 2 + aK * 3) * 24 - aC) := by
  let _ := codeC.instFinM .C
  let _ := codeX.instFinM .C
  let _ := codeY.instFinM .C
  let _ := codeK.instFinM .C
  change Fintype.card ((((Fin aC → codeC.M .C) × (Fin aX → codeX.M .C)) ×
      (Fin aY → codeY.M .C)) × (Fin aK → codeK.M .C)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    codeC_cards.1, codeX_cards.1, codeY_cards.1, codeK_cards.1, ← pow_mul, ← pow_add]
  congr 1; omega

lemma multiBoundaryCode_card_X (aC aX aY aK : ℕ) :
    @Fintype.card ((multiBoundaryCode aC aX aY aK).M .X)
      ((multiBoundaryCode aC aX aY aK).instFinM .X) =
      2 ^ ((aC * 2 + aX * 2 + aY * 2 + aK * 3) * 12 - aX) := by
  let _ := codeC.instFinM .X
  let _ := codeX.instFinM .X
  let _ := codeY.instFinM .X
  let _ := codeK.instFinM .X
  change Fintype.card ((((Fin aC → codeC.M .X) × (Fin aX → codeX.M .X)) ×
      (Fin aY → codeY.M .X)) × (Fin aK → codeK.M .X)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    codeC_cards.2.1, codeX_cards.2.1, codeY_cards.2.1, codeK_cards.2.1, ← pow_mul, ← pow_add]
  congr 1; omega

lemma multiBoundaryCode_card_Y (aC aX aY aK : ℕ) :
    @Fintype.card ((multiBoundaryCode aC aX aY aK).M .Y)
      ((multiBoundaryCode aC aX aY aK).instFinM .Y) =
      2 ^ ((aC * 2 + aX * 2 + aY * 2 + aK * 3) * 12 - aY) := by
  let _ := codeC.instFinM .Y
  let _ := codeX.instFinM .Y
  let _ := codeY.instFinM .Y
  let _ := codeK.instFinM .Y
  change Fintype.card ((((Fin aC → codeC.M .Y) × (Fin aX → codeX.M .Y)) ×
      (Fin aY → codeY.M .Y)) × (Fin aK → codeK.M .Y)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    codeC_cards.2.2.1, codeX_cards.2.2.1, codeY_cards.2.2.1, codeK_cards.2.2.1, ← pow_mul, ← pow_add]
  congr 1; omega

lemma multiBoundaryCode_card_K (aC aX aY aK : ℕ) :
    @Fintype.card ((multiBoundaryCode aC aX aY aK).M .K)
      ((multiBoundaryCode aC aX aY aK).instFinM .K) =
      2 ^ ((aC * 2 + aX * 2 + aY * 2 + aK * 3) * 24 - aK) := by
  let _ := codeC.instFinM .K
  let _ := codeX.instFinM .K
  let _ := codeY.instFinM .K
  let _ := codeK.instFinM .K
  change Fintype.card ((((Fin aC → codeC.M .K) × (Fin aX → codeX.M .K)) ×
      (Fin aY → codeY.M .K)) × (Fin aK → codeK.M .K)) = _
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    codeC_cards.2.2.2, codeX_cards.2.2.2, codeY_cards.2.2.2, codeK_cards.2.2.2, ← pow_mul, ← pow_add]
  congr 1; omega

lemma zeroErrorPolytope_subset_supportedZero :
    ZeroErrorPolytope ⊆ {r | IsSupportedZeroError r} := by
  intro r ⟨hrBox, hrF⟩
  let Δ : Source → ℝ := fun s => bVec s - r s
  have hΔ_nn : ∀ s, 0 ≤ Δ s := fun s => sub_nonneg.mpr (hrBox s).2
  have hΔ_le : ∀ s, Δ s ≤ 24 := fun s => by
    have h1 := (hrBox s).1
    cases s <;> dsimp [Δ, bVec, srcCap] <;> linarith
  let dstar : ℝ := F_lin Δ
  have hdstar_ge : 1 ≤ dstar := by
    have hsum : F_lin Δ = F_lin bVec - F_lin r := by
      unfold F_lin
      rw [sum_source, sum_source, sum_source]
      dsimp only [Δ, fWeight]
      simp only [Nat.cast_ofNat]
      ring
    have hrF' : F_lin r ≤ 167 := by simpa only [Set.mem_ofPred_eq, Nat.cast_ofNat] using hrF
    dsimp only [dstar]
    rw [hsum, F_lin_bVec]
    linarith
  have hdstar_pos : 0 < dstar := by linarith
  let w : Source → ℝ := fun s => 6 * Δ s / dstar
  have hw_nn : ∀ s, 0 ≤ w s := fun s => div_nonneg (by linarith [hΔ_nn s]) (le_of_lt hdstar_pos)
  have hw_sum : 2 * w .C + 2 * w .X + 2 * w .Y + 3 * w .K = 6 := by
    dsimp only [w]
    have hF : 2 * Δ .C + 2 * Δ .X + 2 * Δ .Y + 3 * Δ .K = dstar := by
      unfold dstar F_lin
      rw [sum_source]
      simp [fWeight]
    field_simp [ne_of_gt hdstar_pos]
    linarith
  let M : ℕ → ℕ := fun k => 10 * (k + 1)
  let a : ℕ → Source → ℕ := fun k s => Nat.floor ((M k : ℝ) * w s)
  let N : ℕ → ℕ := fun k => a k .C * 2 + a k .X * 2 + a k .Y * 2 + a k .K * 3
  have ha_le : ∀ k s, (a k s : ℝ) ≤ (M k : ℝ) * w s := fun k s =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw_nn s))
  have ha_gt : ∀ k s, (M k : ℝ) * w s - 1 < (a k s : ℝ) := fun k s => by
    have h := Nat.lt_floor_add_one ((M k : ℝ) * w s)
    linarith
  have hN_le : ∀ k, (N k : ℝ) ≤ 6 * (M k : ℝ) := by
    intro k
    have hC := ha_le k .C; have hX := ha_le k .X; have hY := ha_le k .Y; have hK := ha_le k .K
    have hNcast : (N k : ℝ) = 2 * (a k .C : ℝ) + 2 * (a k .X : ℝ) + 2 * (a k .Y : ℝ) + 3 * (a k .K : ℝ) := by
      dsimp only [N]; push_cast; ring
    rw [hNcast]
    have hlin : 2 * ((M k : ℝ) * w .C) + 2 * ((M k : ℝ) * w .X) +
        2 * ((M k : ℝ) * w .Y) + 3 * ((M k : ℝ) * w .K) = 6 * (M k : ℝ) := by
      calc _ = (M k : ℝ) * (2 * w .C + 2 * w .X + 2 * w .Y + 3 * w .K) := by ring
        _ = (M k : ℝ) * 6 := by rw [hw_sum]
        _ = 6 * (M k : ℝ) := by ring
    linarith
  have hN_gt : ∀ k, 6 * (M k : ℝ) - 9 < (N k : ℝ) := by
    intro k
    have hC := ha_gt k .C; have hX := ha_gt k .X; have hY := ha_gt k .Y; have hK := ha_gt k .K
    have hNcast : (N k : ℝ) = 2 * (a k .C : ℝ) + 2 * (a k .X : ℝ) + 2 * (a k .Y : ℝ) + 3 * (a k .K : ℝ) := by
      dsimp only [N]; push_cast; ring
    rw [hNcast]
    have hlin : 2 * ((M k : ℝ) * w .C) + 2 * ((M k : ℝ) * w .X) +
        2 * ((M k : ℝ) * w .Y) + 3 * ((M k : ℝ) * w .K) = 6 * (M k : ℝ) := by
      calc _ = (M k : ℝ) * (2 * w .C + 2 * w .X + 2 * w .Y + 3 * w .K) := by ring
        _ = (M k : ℝ) * 6 := by rw [hw_sum]
        _ = 6 * (M k : ℝ) := by ring
    linarith
  have hN_pos : ∀ k, 0 < N k := by
    intro k
    have h1 := hN_gt k
    have hM : (10 : ℝ) ≤ (M k : ℝ) := by dsimp only [M]; exact_mod_cast (by omega : 10 ≤ 10 * (k + 1))
    have hR : (0 : ℝ) < (N k : ℝ) := by linarith
    exact_mod_cast hR
  have hN_mono : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h1 := hN_le k
    have h2 := hN_gt (k + 1)
    have hMdiff : (M (k + 1) : ℝ) = (M k : ℝ) + 10 := by
      dsimp only [M]; push_cast; ring
    have hR : (N k : ℝ) < (N (k + 1) : ℝ) := by linarith
    exact_mod_cast hR
  refine ⟨fun s => (hrBox s).1, N, hN_mono, hN_pos,
    fun k => multiBoundaryCode (a k .C) (a k .X) (a k .Y) (a k .K),
    fun k => multiBoundaryCode_isZeroError _ _ _ _, ?_⟩
  intro s ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (216 / (50 * ε))
  refine ⟨K₀, fun k hk => ?_⟩
  have hNk_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hN_pos k)
  have hcard_eq : @Fintype.card ((multiBoundaryCode (a k .C) (a k .X) (a k .Y) (a k .K)).M s)
      ((multiBoundaryCode (a k .C) (a k .X) (a k .Y) (a k .K)).instFinM s) =
      2 ^ (N k * srcCap s - a k s) := by
    cases s
    · exact multiBoundaryCode_card_C _ _ _ _
    · exact multiBoundaryCode_card_X _ _ _ _
    · exact multiBoundaryCode_card_Y _ _ _ _
    · exact multiBoundaryCode_card_K _ _ _ _
  have hsub_le : a k s ≤ N k * srcCap s := by
    cases s <;> dsimp only [N, srcCap] <;> omega
  have hrate_eq : codeRate (N k) (multiBoundaryCode (a k .C) (a k .X) (a k .Y) (a k .K)) s =
      bVec s - (a k s : ℝ) / (N k : ℝ) := by
    unfold codeRate bVec
    rw [Nat.cast_ofNat, hcard_eq]
    have hcast : ((2 ^ (N k * srcCap s - a k s) : ℕ) : ℝ) = (2 : ℝ) ^ (N k * srcCap s - a k s) := by
      push_cast; rfl
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [Nat.cast_sub hsub_le, Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hNk_pos)]
  rw [hrate_eq]
  have ha_bound : (a k s : ℝ) ≤ 6 * (M k : ℝ) * Δ s := by
    have h1 := ha_le k s
    have h2 : w s ≤ 6 * Δ s := by
      dsimp only [w]
      exact div_le_self (by linarith [hΔ_nn s]) hdstar_ge
    calc (a k s : ℝ) ≤ (M k : ℝ) * w s := h1
      _ ≤ (M k : ℝ) * (6 * Δ s) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = 6 * (M k : ℝ) * Δ s := by ring
  have h6M : 6 * (M k : ℝ) ≤ (N k : ℝ) + 9 := by linarith [hN_gt k]
  have ha_div : (a k s : ℝ) / (N k : ℝ) ≤ Δ s + 9 * Δ s / (N k : ℝ) := by
    rw [div_le_iff₀ hNk_pos]
    have hmul : (Δ s + 9 * Δ s / (N k : ℝ)) * (N k : ℝ) = ((N k : ℝ) + 9) * Δ s := by
      field_simp [ne_of_gt hNk_pos]
    rw [hmul]
    exact le_trans ha_bound (mul_le_mul_of_nonneg_right h6M (hΔ_nn s))
  have hN_ge : 50 * ((k + 1 : ℕ) : ℝ) ≤ (N k : ℝ) := by
    have h1 := hN_gt k
    have hM : (M k : ℝ) = 10 * ((k + 1 : ℕ) : ℝ) := by dsimp only [M]; push_cast; ring
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    linarith
  have herr_le : 9 * Δ s / (N k : ℝ) ≤ ε := by
    have hnum : 9 * Δ s ≤ 216 := by linarith [hΔ_le s]
    have hden_pos : (0 : ℝ) < 50 * ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : 9 * Δ s / (N k : ℝ) ≤ 216 / (50 * ((k + 1 : ℕ) : ℝ)) := by
      calc 9 * Δ s / (N k : ℝ)
          ≤ 216 / (N k : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hNk_pos)
        _ ≤ 216 / (50 * ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hN_ge
    have h2 : 216 / (50 * ((k + 1 : ℕ) : ℝ)) ≤ ε := by
      rw [div_le_iff₀ hden_pos]
      have hk_ge : (K₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ k + 1)
      have hlt : 216 / (50 * ε) < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hK₀ hk_ge
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 50 * ε)
      field_simp [ne_of_gt hε] at hmul
      linarith
    exact le_trans h1 h2
  dsimp only [Δ] at ha_div
  linarith

theorem zeroErrorRegion_eq_polytope : ZeroErrorRegion = ZeroErrorPolytope :=
  le_antisymm zeroErrorRegion_subset_polytope
    (subset_trans zeroErrorPolytope_subset_supportedZero subset_closure)

theorem boundaryCodes_proof : boundaryCodesStmt :=
  ⟨⟨codeC, codeC_isZeroError, codeC_cards⟩,
   ⟨codeX, codeX_isZeroError, codeX_cards⟩,
   ⟨codeY, codeY_isZeroError, codeY_cards⟩,
   ⟨codeK, codeK_isZeroError, codeK_cards⟩,
   zeroErrorPolytope_subset_supportedZero,
   zeroErrorRegion_eq_polytope⟩

end DirectedCoding.Network.BinaryCodes
