module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace ZeroErrorNetCoding93.SpecDefs

/-!
# Pure Specification Definitions (`ZeroErrorNetCoding93.SpecDefs`)

Self-contained, proof-free specification of:
1. The 21-vertex, 41-edge directed acyclic network $G$ (Sections 1–2) and its
   general deterministic and randomized blocklength-$n$ network coding models.
2. The closed vanishing-error and zero-error rate regions $\mathcal{R}_{\mathrm{van}}$
   and $\mathcal{R}_0$, the box $B_*$, and the linear inequality $F(r) \le 167$.
3. The finite field $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3+t+1)$, binary syndrome
   matrices $H_n \in \mathbb{F}_2^{2n \times 12n}$, and single-coordinate quadratic fibers.
4. The 72-message equal-rate formulation and the 825-vertex, 1608-edge unit-capacity
   DAG transformation (Section 5).
5. The 23-vertex, 45-edge augmented DAG $G_{\mathrm{aug}}$ and 44-edge deleted DAG
   $G_{\mathrm{del}}$ for the 9-bit zero-error edge-removal discontinuity (Section 6).

Imports Mathlib only; contains zero `theorem` or `lemma` declarations.
-/

/-! ## 1. The 21-vertex, 41-edge base DAG -/

inductive Source : Type
  | C | X | Y | K
  deriving DecidableEq, Repr

def Source.toFin : Source → Fin 4
  | .C => 0
  | .X => 1
  | .Y => 2
  | .K => 3

def Source.ofFin : Fin 4 → Source
  | ⟨0, _⟩ => .C
  | ⟨1, _⟩ => .X
  | ⟨2, _⟩ => .Y
  | ⟨3, _⟩ => .K

def Source.equivFin : Source ≃ Fin 4 where
  toFun := Source.toFin
  invFun := Source.ofFin
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Source := Fintype.ofEquiv (Fin 4) Source.equivFin.symm

inductive Bottleneck : Type
  | A | B | U | V | W
  deriving DecidableEq, Repr

def Bottleneck.toFin : Bottleneck → Fin 5
  | .A => 0
  | .B => 1
  | .U => 2
  | .V => 3
  | .W => 4

def Bottleneck.ofFin : Fin 5 → Bottleneck
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .B
  | ⟨2, _⟩ => .U
  | ⟨3, _⟩ => .V
  | ⟨4, _⟩ => .W

def Bottleneck.equivFin : Bottleneck ≃ Fin 5 where
  toFun := Bottleneck.toFin
  invFun := Bottleneck.ofFin
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Bottleneck := Fintype.ofEquiv (Fin 5) Bottleneck.equivFin.symm

inductive Sink : Type
  | T | T_X | T_Y | T_C | L_A | L_B | L_C
  deriving DecidableEq, Repr

def Sink.toFin : Sink → Fin 7
  | .T => 0
  | .T_X => 1
  | .T_Y => 2
  | .T_C => 3
  | .L_A => 4
  | .L_B => 5
  | .L_C => 6

def Sink.ofFin : Fin 7 → Sink
  | ⟨0, _⟩ => .T
  | ⟨1, _⟩ => .T_X
  | ⟨2, _⟩ => .T_Y
  | ⟨3, _⟩ => .T_C
  | ⟨4, _⟩ => .L_A
  | ⟨5, _⟩ => .L_B
  | ⟨6, _⟩ => .L_C

def Sink.equivFin : Sink ≃ Fin 7 where
  toFun := Sink.toFin
  invFun := Sink.ofFin
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Sink := Fintype.ofEquiv (Fin 7) Sink.equivFin.symm

inductive Vertex : Type
  | src (s : Source)
  | pNode (e : Bottleneck)
  | qNode (e : Bottleneck)
  | sink (t : Sink)
  deriving DecidableEq, Repr

def Vertex.equivSum : Vertex ≃ Source ⊕ Bottleneck ⊕ Bottleneck ⊕ Sink where
  toFun
    | .src s => Sum.inl s
    | .pNode e => Sum.inr (Sum.inl e)
    | .qNode e => Sum.inr (Sum.inr (Sum.inl e))
    | .sink t => Sum.inr (Sum.inr (Sum.inr t))
  invFun
    | Sum.inl s => .src s
    | Sum.inr (Sum.inl e) => .pNode e
    | Sum.inr (Sum.inr (Sum.inl e)) => .qNode e
    | Sum.inr (Sum.inr (Sum.inr t)) => .sink t
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with s | e | e | t <;> rfl

instance : Fintype Vertex :=
  Fintype.ofEquiv (Source ⊕ Bottleneck ⊕ Bottleneck ⊕ Sink) Vertex.equivSum.symm

def vertexLayer : Vertex → ℕ
  | .src _ => 0
  | .pNode _ => 1
  | .qNode _ => 2
  | .sink _ => 3

def srcCap : Source → ℕ
  | .C => 24
  | .X => 12
  | .Y => 12
  | .K => 24

def bnCap : Bottleneck → ℕ
  | .A => 26
  | .B => 24
  | .U => 12
  | .V => 21
  | .W => 24

inductive Edge : Type
  -- 13 edges from sources to bottleneck inputs p_E
  | sC_pA | sX_pA
  | sC_pB | sY_pB
  | sC_pU | sX_pU | sY_pU
  | sX_pV | sY_pV
  | sC_pW | sX_pW | sY_pW | sK_pW
  -- 5 bottleneck edges p_E -> q_E
  | bnA | bnB | bnU | bnV | bnW
  -- 13 edges from bottleneck outputs q_E to sinks
  | qA_T | qB_T
  | qW_TX | qW_TY | qW_TC
  | qW_LA | qA_LA | qU_LA
  | qW_LB | qB_LB | qU_LB
  | qW_LC | qV_LC
  -- 10 direct edges from sources to sinks
  | sC_TX | sY_TX | sK_TX
  | sC_TY | sX_TY | sK_TY
  | sX_TC | sY_TC | sK_TC
  | sC_LC
  deriving DecidableEq, Repr

def Edge.toFin : Edge → Fin 41
  | .sC_pA => 0  | .sX_pA => 1  | .sC_pB => 2  | .sY_pB => 3
  | .sC_pU => 4  | .sX_pU => 5  | .sY_pU => 6  | .sX_pV => 7
  | .sY_pV => 8  | .sC_pW => 9  | .sX_pW => 10 | .sY_pW => 11 | .sK_pW => 12
  | .bnA => 13   | .bnB => 14   | .bnU => 15   | .bnV => 16   | .bnW => 17
  | .qA_T => 18  | .qB_T => 19  | .qW_TX => 20 | .qW_TY => 21 | .qW_TC => 22
  | .qW_LA => 23 | .qA_LA => 24 | .qU_LA => 25 | .qW_LB => 26 | .qB_LB => 27
  | .qU_LB => 28 | .qW_LC => 29 | .qV_LC => 30
  | .sC_TX => 31 | .sY_TX => 32 | .sK_TX => 33 | .sC_TY => 34 | .sX_TY => 35
  | .sK_TY => 36 | .sX_TC => 37 | .sY_TC => 38 | .sK_TC => 39 | .sC_LC => 40

def Edge.ofFin : Fin 41 → Edge
  | ⟨0, _⟩ => .sC_pA  | ⟨1, _⟩ => .sX_pA  | ⟨2, _⟩ => .sC_pB  | ⟨3, _⟩ => .sY_pB
  | ⟨4, _⟩ => .sC_pU  | ⟨5, _⟩ => .sX_pU  | ⟨6, _⟩ => .sY_pU  | ⟨7, _⟩ => .sX_pV
  | ⟨8, _⟩ => .sY_pV  | ⟨9, _⟩ => .sC_pW  | ⟨10, _⟩ => .sX_pW | ⟨11, _⟩ => .sY_pW
  | ⟨12, _⟩ => .sK_pW | ⟨13, _⟩ => .bnA   | ⟨14, _⟩ => .bnB   | ⟨15, _⟩ => .bnU
  | ⟨16, _⟩ => .bnV   | ⟨17, _⟩ => .bnW   | ⟨18, _⟩ => .qA_T  | ⟨19, _⟩ => .qB_T
  | ⟨20, _⟩ => .qW_TX | ⟨21, _⟩ => .qW_TY | ⟨22, _⟩ => .qW_TC | ⟨23, _⟩ => .qW_LA
  | ⟨24, _⟩ => .qA_LA | ⟨25, _⟩ => .qU_LA | ⟨26, _⟩ => .qW_LB | ⟨27, _⟩ => .qB_LB
  | ⟨28, _⟩ => .qU_LB | ⟨29, _⟩ => .qW_LC | ⟨30, _⟩ => .qV_LC | ⟨31, _⟩ => .sC_TX
  | ⟨32, _⟩ => .sY_TX | ⟨33, _⟩ => .sK_TX | ⟨34, _⟩ => .sC_TY | ⟨35, _⟩ => .sX_TY
  | ⟨36, _⟩ => .sK_TY | ⟨37, _⟩ => .sX_TC | ⟨38, _⟩ => .sY_TC | ⟨39, _⟩ => .sK_TC
  | ⟨_, _⟩ => .sC_LC

def Edge.equivFin : Edge ≃ Fin 41 where
  toFun := Edge.toFin
  invFun := Edge.ofFin
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Edge := Fintype.ofEquiv (Fin 41) Edge.equivFin.symm

def edgeSrc : Edge → Vertex
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => .src .C
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => .src .X
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => .src .Y
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => .src .K
  | .bnA => .pNode .A
  | .bnB => .pNode .B
  | .bnU => .pNode .U
  | .bnV => .pNode .V
  | .bnW => .pNode .W
  | .qA_T | .qA_LA => .qNode .A
  | .qB_T | .qB_LB => .qNode .B
  | .qU_LA | .qU_LB => .qNode .U
  | .qV_LC => .qNode .V
  | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => .qNode .W

def edgeDst : Edge → Vertex
  | .sC_pA | .sX_pA => .pNode .A
  | .sC_pB | .sY_pB => .pNode .B
  | .sC_pU | .sX_pU | .sY_pU => .pNode .U
  | .sX_pV | .sY_pV => .pNode .V
  | .sC_pW | .sX_pW | .sY_pW | .sK_pW => .pNode .W
  | .bnA => .qNode .A
  | .bnB => .qNode .B
  | .bnU => .qNode .U
  | .bnV => .qNode .V
  | .bnW => .qNode .W
  | .qA_T | .qB_T => .sink .T
  | .qW_TX | .sC_TX | .sY_TX | .sK_TX => .sink .T_X
  | .qW_TY | .sC_TY | .sX_TY | .sK_TY => .sink .T_Y
  | .qW_TC | .sX_TC | .sY_TC | .sK_TC => .sink .T_C
  | .qW_LA | .qA_LA | .qU_LA => .sink .L_A
  | .qW_LB | .qB_LB | .qU_LB => .sink .L_B
  | .qW_LC | .qV_LC | .sC_LC => .sink .L_C

def edgeCap : Edge → ℕ
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => srcCap .C
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => srcCap .X
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => srcCap .Y
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => srcCap .K
  | .bnA | .qA_T | .qA_LA => bnCap .A
  | .bnB | .qB_T | .qB_LB => bnCap .B
  | .bnU | .qU_LA | .qU_LB => bnCap .U
  | .bnV | .qV_LC => bnCap .V
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => bnCap .W

def bnEdge : Bottleneck → Edge
  | .A => .bnA
  | .B => .bnB
  | .U => .bnU
  | .V => .bnV
  | .W => .bnW

inductive DirPath : Vertex → Vertex → ℕ → Prop
  | nil (v : Vertex) : DirPath v v 0
  | cons {u v w : Vertex} {k : ℕ} (e : Edge) (hs : edgeSrc e = u) (hd : edgeDst e = v)
      (rest : DirPath v w k) : DirPath u w (k + 1)

/-! ## 2. General Operational Network Coding Model on $G$ -/

abbrev InEdge (v : Vertex) : Type := {e : Edge // edgeDst e = v}

def VertexInput (M : Source → Type) (Alp : Edge → Type) : Vertex → Type
  | .src s => M s
  | v => (e : InEdge v) → Alp e.1

def SinkDemand (M : Source → Type) : Sink → Type
  | .T => M .C × M .X × M .Y
  | .T_X => M .X
  | .T_Y => M .Y
  | .T_C => M .C
  | .L_A => M .K
  | .L_B => M .K
  | .L_C => M .K

def trueDemand {M : Source → Type} (msg : ∀ s, M s) : (t : Sink) → SinkDemand M t
  | .T => (msg .C, msg .X, msg .Y)
  | .T_X => msg .X
  | .T_Y => msg .Y
  | .T_C => msg .C
  | .L_A => msg .K
  | .L_B => msg .K
  | .L_C => msg .K

structure NetworkCode (n : ℕ) where
  M : Source → Type
  instFinM : ∀ s, Fintype (M s)
  instNeM : ∀ s, Nonempty (M s)
  Alp : Edge → Type
  instFinAlp : ∀ e, Fintype (Alp e)
  cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ (n * edgeCap e)
  enc : ∀ e : Edge, VertexInput M Alp (edgeSrc e) → Alp e
  dec : ∀ t : Sink, VertexInput M Alp (Vertex.sink t) → SinkDemand M t

def evalBn {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s) :
    (E : Bottleneck) → code.Alp (bnEdge E)
  | .A => code.enc .bnA (fun ⟨e, he⟩ =>
      match e, he with
      | .sC_pA, _ => code.enc .sC_pA (msg .C)
      | .sX_pA, _ => code.enc .sX_pA (msg .X))
  | .B => code.enc .bnB (fun ⟨e, he⟩ =>
      match e, he with
      | .sC_pB, _ => code.enc .sC_pB (msg .C)
      | .sY_pB, _ => code.enc .sY_pB (msg .Y))
  | .U => code.enc .bnU (fun ⟨e, he⟩ =>
      match e, he with
      | .sC_pU, _ => code.enc .sC_pU (msg .C)
      | .sX_pU, _ => code.enc .sX_pU (msg .X)
      | .sY_pU, _ => code.enc .sY_pU (msg .Y))
  | .V => code.enc .bnV (fun ⟨e, he⟩ =>
      match e, he with
      | .sX_pV, _ => code.enc .sX_pV (msg .X)
      | .sY_pV, _ => code.enc .sY_pV (msg .Y))
  | .W => code.enc .bnW (fun ⟨e, he⟩ =>
      match e, he with
      | .sC_pW, _ => code.enc .sC_pW (msg .C)
      | .sX_pW, _ => code.enc .sX_pW (msg .X)
      | .sY_pW, _ => code.enc .sY_pW (msg .Y)
      | .sK_pW, _ => code.enc .sK_pW (msg .K))

def evalEdge {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s) :
    (e : Edge) → code.Alp e
  | .sC_pA => code.enc .sC_pA (msg .C)
  | .sX_pA => code.enc .sX_pA (msg .X)
  | .sC_pB => code.enc .sC_pB (msg .C)
  | .sY_pB => code.enc .sY_pB (msg .Y)
  | .sC_pU => code.enc .sC_pU (msg .C)
  | .sX_pU => code.enc .sX_pU (msg .X)
  | .sY_pU => code.enc .sY_pU (msg .Y)
  | .sX_pV => code.enc .sX_pV (msg .X)
  | .sY_pV => code.enc .sY_pV (msg .Y)
  | .sC_pW => code.enc .sC_pW (msg .C)
  | .sX_pW => code.enc .sX_pW (msg .X)
  | .sY_pW => code.enc .sY_pW (msg .Y)
  | .sK_pW => code.enc .sK_pW (msg .K)
  | .bnA => evalBn code msg .A
  | .bnB => evalBn code msg .B
  | .bnU => evalBn code msg .U
  | .bnV => evalBn code msg .V
  | .bnW => evalBn code msg .W
  | .qA_T => code.enc .qA_T (fun ⟨e, he⟩ => match e, he with | .bnA, _ => evalBn code msg .A)
  | .qB_T => code.enc .qB_T (fun ⟨e, he⟩ => match e, he with | .bnB, _ => evalBn code msg .B)
  | .qW_TX => code.enc .qW_TX (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qW_TY => code.enc .qW_TY (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qW_TC => code.enc .qW_TC (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qW_LA => code.enc .qW_LA (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qA_LA => code.enc .qA_LA (fun ⟨e, he⟩ => match e, he with | .bnA, _ => evalBn code msg .A)
  | .qU_LA => code.enc .qU_LA (fun ⟨e, he⟩ => match e, he with | .bnU, _ => evalBn code msg .U)
  | .qW_LB => code.enc .qW_LB (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qB_LB => code.enc .qB_LB (fun ⟨e, he⟩ => match e, he with | .bnB, _ => evalBn code msg .B)
  | .qU_LB => code.enc .qU_LB (fun ⟨e, he⟩ => match e, he with | .bnU, _ => evalBn code msg .U)
  | .qW_LC => code.enc .qW_LC (fun ⟨e, he⟩ => match e, he with | .bnW, _ => evalBn code msg .W)
  | .qV_LC => code.enc .qV_LC (fun ⟨e, he⟩ => match e, he with | .bnV, _ => evalBn code msg .V)
  | .sC_TX => code.enc .sC_TX (msg .C)
  | .sY_TX => code.enc .sY_TX (msg .Y)
  | .sK_TX => code.enc .sK_TX (msg .K)
  | .sC_TY => code.enc .sC_TY (msg .C)
  | .sX_TY => code.enc .sX_TY (msg .X)
  | .sK_TY => code.enc .sK_TY (msg .K)
  | .sX_TC => code.enc .sX_TC (msg .X)
  | .sY_TC => code.enc .sY_TC (msg .Y)
  | .sK_TC => code.enc .sK_TC (msg .K)
  | .sC_LC => code.enc .sC_LC (msg .C)

def evalSink {n : ℕ} (code : NetworkCode n) (t : Sink) (msg : ∀ s, code.M s) :
    SinkDemand code.M t :=
  code.dec t (fun e => evalEdge code msg e.1)

def codeError {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s) : Prop :=
  ∃ t : Sink, evalSink code t msg ≠ trueDemand msg t

def IsZeroError {n : ℕ} (code : NetworkCode n) : Prop :=
  ∀ msg : ∀ s, code.M s, ¬ codeError code msg

noncomputable def avgError {n : ℕ} (code : NetworkCode n) : ℝ :=
  letI : ∀ s, Fintype (code.M s) := code.instFinM
  letI : DecidablePred (codeError code) := Classical.decPred _
  ((Finset.univ.filter (codeError code)).card : ℝ) /
    (Fintype.card (∀ s, code.M s) : ℝ)

noncomputable def bnImageCard {n : ℕ} (code : NetworkCode n) (E : Bottleneck) : ℕ :=
  letI : ∀ s, Fintype (code.M s) := code.instFinM
  letI : DecidableEq (code.Alp (bnEdge E)) := Classical.decEq _
  (Finset.univ.image (fun msg : ∀ s, code.M s => evalBn code msg E)).card

noncomputable def codeRate (n : ℕ) (code : NetworkCode n) : Source → ℝ :=
  fun s => Real.logb 2 (@Fintype.card (code.M s) (code.instFinM s) : ℝ) / (n : ℝ)

/-! ### Randomized Codes (Shared Independent Coins) -/

structure RandomizedNetworkCode (n : ℕ) where
  M : Source → Type
  instFinM : ∀ s, Fintype (M s)
  instNeM : ∀ s, Nonempty (M s)
  Coin : Type
  instFinCoin : Fintype Coin
  prob : Coin → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : @Finset.sum Coin ℝ _ (@Finset.univ Coin instFinCoin) prob = 1
  codeOf : Coin → NetworkCode n
  sameM : ∀ ω s, (codeOf ω).M s = M s
  sameFinM : ∀ ω s, HEq ((codeOf ω).instFinM s) (instFinM s)

noncomputable def randAvgError {n : ℕ} (rcode : RandomizedNetworkCode n) : ℝ :=
  letI : Fintype rcode.Coin := rcode.instFinCoin
  ∑ ω : rcode.Coin, rcode.prob ω * avgError (rcode.codeOf ω)

/-! ## 3. Rate Regions, Target Polytopes, and Linear Functional -/

def bVec : Source → ℝ := fun s => (srcCap s : ℝ)

def fWeight : Source → ℝ
  | .C => 2
  | .X => 2
  | .Y => 2
  | .K => 3

def F_lin (r : Source → ℝ) : ℝ := ∑ s : Source, fWeight s * r s

def BoxB : Set (Source → ℝ) := {r | ∀ s : Source, 0 ≤ r s ∧ r s ≤ bVec s}

def ZeroErrorPolytope : Set (Source → ℝ) := BoxB ∩ {r | F_lin r ≤ 167}

def IsSupportedZeroError (r : Source → ℝ) : Prop :=
  (∀ s : Source, 0 ≤ r s) ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, NetworkCode (n k)),
      (∀ k, IsZeroError (codes k)) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ codeRate (n k) (codes k) s

def IsSupportedVanishingError (r : Source → ℝ) : Prop :=
  (∀ s : Source, 0 ≤ r s) ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, NetworkCode (n k)),
      Filter.Tendsto (fun k => avgError (codes k)) Filter.atTop (nhds 0) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ codeRate (n k) (codes k) s

def ZeroErrorRegion : Set (Source → ℝ) := closure {r | IsSupportedZeroError r}

def VanishingErrorRegion : Set (Source → ℝ) := closure {r | IsSupportedVanishingError r}

/-! ## 4. Finite Field $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3+t+1)$ and Syndrome Matrices -/

abbrev GF8 : Type := Fin 3 → ZMod 2

def gf8One : GF8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def gf8Mul (a b : GF8) : GF8
  | ⟨0, _⟩ => a 0 * b 0 + a 1 * b 2 + a 2 * b 1
  | ⟨1, _⟩ => a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2
  | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2

abbrev SyndromeMatrix (n : ℕ) : Type :=
  Matrix (Fin (2 * n)) (Fin (4 * n) × Fin 3) (ZMod 2)

def syndromeGoodOn {n : ℕ} (H : SyndromeMatrix n) (E : Finset (Fin (4 * n))) : Prop :=
  ∀ v : Fin (4 * n) → GF8, (∀ i, i ∉ E → v i = 0) →
    H.mulVec (Function.uncurry v) = 0 → v = 0

def coincidenceSet {n : ℕ} (x y : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) :=
  Finset.univ.filter (fun i => x i = y i)

def zeroSet {n : ℕ} (z : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) :=
  Finset.univ.filter (fun i => z i = 0)

noncomputable def syndromeFailFrac {n : ℕ} (H : SyndromeMatrix n) : ℝ :=
  letI : DecidablePred (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2)) := Classical.decPred _
  ((Finset.univ.filter (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
    (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)

/-! ### Single-Coordinate Quadratic Fiber Profile -/

def quadParams (a b x y : GF8) : GF8 × GF8 :=
  (a + x + y, b + gf8Mul x y)

def lineObsLeft (a b x : GF8) : GF8 × GF8 := (x, gf8Mul a x + b)

def lineObsRight (a b y : GF8) : GF8 × GF8 := (y, gf8Mul a y + b)

def quadFiber (de : GF8 × GF8) : Finset ((GF8 × GF8) × (GF8 × GF8)) :=
  Finset.univ.filter (fun q : (GF8 × GF8) × (GF8 × GF8) =>
    quadParams q.1.1 q.1.2 q.2.1 q.2.2 = de)

def quadFiberLineSlice (de ab : GF8 × GF8) : Finset (GF8 × GF8) :=
  Finset.univ.filter (fun xy : GF8 × GF8 => quadParams ab.1 ab.2 xy.1 xy.2 = de)

/-! ## 5. Equal-Rate (72-Message) and Unit-Edge Formulations (Section 5) -/

abbrev EqualRateIdx : Type := Σ s : Source, Fin (srcCap s)

structure EqualRateCode (n : ℕ) where
  Msg : EqualRateIdx → Type
  instFinMsg : ∀ i, Fintype (Msg i)
  instNeMsg : ∀ i, Nonempty (Msg i)
  Alp : Edge → Type
  instFinAlp : ∀ e, Fintype (Alp e)
  cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ (n * edgeCap e)
  enc : ∀ e : Edge,
    VertexInput (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) Alp (edgeSrc e) → Alp e
  dec : ∀ t : Sink,
    VertexInput (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) Alp (Vertex.sink t) →
    SinkDemand (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) t

def EqualRateCode.toNetworkCode {n : ℕ} (ec : EqualRateCode n) : NetworkCode n where
  M := fun s => (j : Fin (srcCap s)) → ec.Msg ⟨s, j⟩
  instFinM := fun s =>
    letI : ∀ j : Fin (srcCap s), Fintype (ec.Msg ⟨s, j⟩) := fun j => ec.instFinMsg ⟨s, j⟩
    inferInstance
  instNeM := fun s =>
    letI : ∀ j : Fin (srcCap s), Nonempty (ec.Msg ⟨s, j⟩) := fun j => ec.instNeMsg ⟨s, j⟩
    inferInstance
  Alp := ec.Alp
  instFinAlp := ec.instFinAlp
  cap_ok := ec.cap_ok
  enc := ec.enc
  dec := ec.dec

def EqualRateZeroSupported (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, EqualRateCode (n k)),
      (∀ k, IsZeroError (codes k).toNetworkCode) ∧
      ∀ i : EqualRateIdx, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀,
        R - ε ≤ Real.logb 2 (@Fintype.card ((codes k).Msg i) ((codes k).instFinMsg i) : ℝ) / (n k : ℝ)

def EqualRateVanSupported (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, EqualRateCode (n k)),
      Filter.Tendsto (fun k => avgError (codes k).toNetworkCode) Filter.atTop (nhds 0) ∧
      ∀ i : EqualRateIdx, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀,
        R - ε ≤ Real.logb 2 (@Fintype.card ((codes k).Msg i) ((codes k).instFinMsg i) : ℝ) / (n k : ℝ)

def EqualRateZeroRegion : Set ℝ := closure {R | EqualRateZeroSupported R}

def EqualRateVanRegion : Set ℝ := closure {R | EqualRateVanSupported R}

/-! ### Unit-Edge Two-Hop Replacement DAG ($G_{\mathrm{unit}}$) -/

abbrev EdgeLane : Type := Σ e : Edge, Fin (edgeCap e)

inductive UnitVertex : Type
  | orig (v : Vertex)
  | mid (lane : EdgeLane)
  deriving DecidableEq

def UnitVertex.equivSum : UnitVertex ≃ Vertex ⊕ EdgeLane where
  toFun
    | .orig v => Sum.inl v
    | .mid l => Sum.inr l
  invFun
    | Sum.inl v => .orig v
    | Sum.inr l => .mid l
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with v | l <;> rfl

instance : Fintype UnitVertex := Fintype.ofEquiv (Vertex ⊕ EdgeLane) UnitVertex.equivSum.symm

inductive UnitEdge : Type
  | leg1 (lane : EdgeLane)
  | leg2 (lane : EdgeLane)
  deriving DecidableEq

def UnitEdge.equivSum : UnitEdge ≃ EdgeLane ⊕ EdgeLane where
  toFun
    | .leg1 l => Sum.inl l
    | .leg2 l => Sum.inr l
  invFun
    | Sum.inl l => .leg1 l
    | Sum.inr l => .leg2 l
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with l | l <;> rfl

instance : Fintype UnitEdge := Fintype.ofEquiv (EdgeLane ⊕ EdgeLane) UnitEdge.equivSum.symm

def unitEdgeSrc : UnitEdge → UnitVertex
  | .leg1 ⟨e, _⟩ => .orig (edgeSrc e)
  | .leg2 lane => .mid lane

def unitEdgeDst : UnitEdge → UnitVertex
  | .leg1 lane => .mid lane
  | .leg2 ⟨e, _⟩ => .orig (edgeDst e)

abbrev UnitInEdge (v : UnitVertex) : Type := {ue : UnitEdge // unitEdgeDst ue = v}

def UnitVertexInput (M : Source → Type) (Alp : UnitEdge → Type) : UnitVertex → Type
  | .orig (.src s) => M s
  | v => (ue : UnitInEdge v) → Alp ue.1

structure UnitNetworkCode (n : ℕ) where
  M : Source → Type
  instFinM : ∀ s, Fintype (M s)
  instNeM : ∀ s, Nonempty (M s)
  Alp : UnitEdge → Type
  instFinAlp : ∀ ue, Fintype (Alp ue)
  cap_ok : ∀ ue, @Fintype.card (Alp ue) (instFinAlp ue) ≤ 2 ^ n
  enc : ∀ ue : UnitEdge, UnitVertexInput M Alp (unitEdgeSrc ue) → Alp ue
  dec : ∀ t : Sink, UnitVertexInput M Alp (.orig (.sink t)) → SinkDemand M t

def evalUnitLane {n : ℕ} (uc : UnitNetworkCode n) (msg : ∀ s, uc.M s) :
    (e : Edge) → (idx : Fin (edgeCap e)) → uc.Alp (.leg2 ⟨e, idx⟩) :=
  let sendLeg2 (e : Edge) (idx : Fin (edgeCap e)) (val1 : uc.Alp (.leg1 ⟨e, idx⟩)) :
      uc.Alp (.leg2 ⟨e, idx⟩) :=
    uc.enc (.leg2 ⟨e, idx⟩) (fun ⟨ue, hue⟩ =>
      match ue, hue with
      | .leg1 l', h' => by
          have hl : l' = ⟨e, idx⟩ := UnitVertex.mid.inj h'
          exact hl ▸ val1)
  let evalSrcLane (e : Edge) (s : Source) (hs : edgeSrc e = .src s) (idx : Fin (edgeCap e)) :
      uc.Alp (.leg2 ⟨e, idx⟩) :=
    sendLeg2 e idx (uc.enc (.leg1 ⟨e, idx⟩) (by
      change UnitVertexInput uc.M uc.Alp (.orig (edgeSrc e))
      rw [hs]
      exact msg s))
  let evalBnLane (E : Bottleneck) (idx : Fin (edgeCap (bnEdge E))) :
      uc.Alp (.leg2 ⟨bnEdge E, idx⟩) :=
    sendLeg2 (bnEdge E) idx (uc.enc (.leg1 ⟨bnEdge E, idx⟩) (by
      change UnitVertexInput uc.M uc.Alp (.orig (edgeSrc (bnEdge E)))
      have hsrc : edgeSrc (bnEdge E) = .pNode E := by cases E <;> rfl
      rw [hsrc]
      exact fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨e', idx'⟩, h' => by
            have hd : edgeDst e' = .pNode E := UnitVertex.orig.inj h'
            exact match e', hd, idx' with
            | .sC_pA, _, i => evalSrcLane .sC_pA .C rfl i
            | .sX_pA, _, i => evalSrcLane .sX_pA .X rfl i
            | .sC_pB, _, i => evalSrcLane .sC_pB .C rfl i
            | .sY_pB, _, i => evalSrcLane .sY_pB .Y rfl i
            | .sC_pU, _, i => evalSrcLane .sC_pU .C rfl i
            | .sX_pU, _, i => evalSrcLane .sX_pU .X rfl i
            | .sY_pU, _, i => evalSrcLane .sY_pU .Y rfl i
            | .sX_pV, _, i => evalSrcLane .sX_pV .X rfl i
            | .sY_pV, _, i => evalSrcLane .sY_pV .Y rfl i
            | .sC_pW, _, i => evalSrcLane .sC_pW .C rfl i
            | .sX_pW, _, i => evalSrcLane .sX_pW .X rfl i
            | .sY_pW, _, i => evalSrcLane .sY_pW .Y rfl i
            | .sK_pW, _, i => evalSrcLane .sK_pW .K rfl i))
  fun e idx =>
    match e, idx with
    | .sC_pA, i => evalSrcLane .sC_pA .C rfl i
    | .sX_pA, i => evalSrcLane .sX_pA .X rfl i
    | .sC_pB, i => evalSrcLane .sC_pB .C rfl i
    | .sY_pB, i => evalSrcLane .sY_pB .Y rfl i
    | .sC_pU, i => evalSrcLane .sC_pU .C rfl i
    | .sX_pU, i => evalSrcLane .sX_pU .X rfl i
    | .sY_pU, i => evalSrcLane .sY_pU .Y rfl i
    | .sX_pV, i => evalSrcLane .sX_pV .X rfl i
    | .sY_pV, i => evalSrcLane .sY_pV .Y rfl i
    | .sC_pW, i => evalSrcLane .sC_pW .C rfl i
    | .sX_pW, i => evalSrcLane .sX_pW .X rfl i
    | .sY_pW, i => evalSrcLane .sY_pW .Y rfl i
    | .sK_pW, i => evalSrcLane .sK_pW .K rfl i
    | .bnA, i => evalBnLane .A i
    | .bnB, i => evalBnLane .B i
    | .bnU, i => evalBnLane .U i
    | .bnV, i => evalBnLane .V i
    | .bnW, i => evalBnLane .W i
    | .qA_T, i => sendLeg2 .qA_T i (uc.enc (.leg1 ⟨.qA_T, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnA, j⟩, _ => evalBnLane .A j))
    | .qB_T, i => sendLeg2 .qB_T i (uc.enc (.leg1 ⟨.qB_T, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnB, j⟩, _ => evalBnLane .B j))
    | .qW_TX, i => sendLeg2 .qW_TX i (uc.enc (.leg1 ⟨.qW_TX, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qW_TY, i => sendLeg2 .qW_TY i (uc.enc (.leg1 ⟨.qW_TY, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qW_TC, i => sendLeg2 .qW_TC i (uc.enc (.leg1 ⟨.qW_TC, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qW_LA, i => sendLeg2 .qW_LA i (uc.enc (.leg1 ⟨.qW_LA, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qA_LA, i => sendLeg2 .qA_LA i (uc.enc (.leg1 ⟨.qA_LA, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnA, j⟩, _ => evalBnLane .A j))
    | .qU_LA, i => sendLeg2 .qU_LA i (uc.enc (.leg1 ⟨.qU_LA, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnU, j⟩, _ => evalBnLane .U j))
    | .qW_LB, i => sendLeg2 .qW_LB i (uc.enc (.leg1 ⟨.qW_LB, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qB_LB, i => sendLeg2 .qB_LB i (uc.enc (.leg1 ⟨.qB_LB, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnB, j⟩, _ => evalBnLane .B j))
    | .qU_LB, i => sendLeg2 .qU_LB i (uc.enc (.leg1 ⟨.qU_LB, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnU, j⟩, _ => evalBnLane .U j))
    | .qW_LC, i => sendLeg2 .qW_LC i (uc.enc (.leg1 ⟨.qW_LC, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnW, j⟩, _ => evalBnLane .W j))
    | .qV_LC, i => sendLeg2 .qV_LC i (uc.enc (.leg1 ⟨.qV_LC, i⟩) (fun ⟨ue, hue⟩ =>
        match ue, hue with
        | .leg2 ⟨.bnV, j⟩, _ => evalBnLane .V j))
    | .sC_TX, i => evalSrcLane .sC_TX .C rfl i
    | .sY_TX, i => evalSrcLane .sY_TX .Y rfl i
    | .sK_TX, i => evalSrcLane .sK_TX .K rfl i
    | .sC_TY, i => evalSrcLane .sC_TY .C rfl i
    | .sX_TY, i => evalSrcLane .sX_TY .X rfl i
    | .sK_TY, i => evalSrcLane .sK_TY .K rfl i
    | .sX_TC, i => evalSrcLane .sX_TC .X rfl i
    | .sY_TC, i => evalSrcLane .sY_TC .Y rfl i
    | .sK_TC, i => evalSrcLane .sK_TC .K rfl i
    | .sC_LC, i => evalSrcLane .sC_LC .C rfl i

def evalUnitSink {n : ℕ} (uc : UnitNetworkCode n) (t : Sink) (msg : ∀ s, uc.M s) :
    SinkDemand uc.M t :=
  uc.dec t (fun ⟨ue, hue⟩ =>
    match ue, hue with
    | .leg2 ⟨e, i⟩, _ => evalUnitLane uc msg e i)

def unitCodeError {n : ℕ} (uc : UnitNetworkCode n) (msg : ∀ s, uc.M s) : Prop :=
  ∃ t : Sink, evalUnitSink uc t msg ≠ trueDemand msg t

def IsUnitZeroError {n : ℕ} (uc : UnitNetworkCode n) : Prop :=
  ∀ msg : ∀ s, uc.M s, ¬ unitCodeError uc msg

noncomputable def unitAvgError {n : ℕ} (uc : UnitNetworkCode n) : ℝ :=
  letI : ∀ s, Fintype (uc.M s) := uc.instFinM
  letI : DecidablePred (unitCodeError uc) := Classical.decPred _
  ((Finset.univ.filter (unitCodeError uc)).card : ℝ) /
    (Fintype.card (∀ s, uc.M s) : ℝ)

noncomputable def unitCodeRate (n : ℕ) (uc : UnitNetworkCode n) : Source → ℝ :=
  fun s => Real.logb 2 (@Fintype.card (uc.M s) (uc.instFinM s) : ℝ) / (n : ℝ)

def UnitZeroErrorRegion : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, UnitNetworkCode (n k)),
      (∀ k, IsUnitZeroError (codes k)) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ unitCodeRate (n k) (codes k) s}

def UnitVanishingErrorRegion : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, UnitNetworkCode (n k)),
      Filter.Tendsto (fun k => unitAvgError (codes k)) Filter.atTop (nhds 0) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ unitCodeRate (n k) (codes k) s}

/-! ## 6. The 23-Vertex, 45-Edge Augmented DAG $G_{\mathrm{aug}}$ and Deleted DAG $G_{\mathrm{del}}$ -/

inductive AugVertex : Type
  | src (s : Source)
  | gNode
  | rNode
  | pNode (e : Bottleneck)
  | qNode (e : Bottleneck)
  | sink (t : Sink)
  deriving DecidableEq, Repr

def AugVertex.equivSum : AugVertex ≃ Source ⊕ Bool ⊕ Bottleneck ⊕ Bottleneck ⊕ Sink where
  toFun
    | .src s => Sum.inl s
    | .gNode => Sum.inr (Sum.inl false)
    | .rNode => Sum.inr (Sum.inl true)
    | .pNode e => Sum.inr (Sum.inr (Sum.inl e))
    | .qNode e => Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))
    | .sink t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))
  invFun
    | Sum.inl s => .src s
    | Sum.inr (Sum.inl false) => .gNode
    | Sum.inr (Sum.inl true) => .rNode
    | Sum.inr (Sum.inr (Sum.inl e)) => .pNode e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => .qNode e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => .sink t
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with s | (b | e | e | t)
    · rfl
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl

instance : Fintype AugVertex :=
  Fintype.ofEquiv (Source ⊕ Bool ⊕ Bottleneck ⊕ Bottleneck ⊕ Sink) AugVertex.equivSum.symm

def augVertexLayer : AugVertex → ℕ
  | .src _ => 0
  | .gNode => 1
  | .rNode => 2
  | .pNode _ => 3
  | .qNode _ => 4
  | .sink _ => 5

inductive DelEdge : Type
  | old (e : Edge)
  | sX_r
  | sX_g
  | sY_g
  deriving DecidableEq, Repr

def DelEdge.equivSum : DelEdge ≃ Edge ⊕ Fin 3 where
  toFun
    | .old e => Sum.inl e
    | .sX_r => Sum.inr 0
    | .sX_g => Sum.inr 1
    | .sY_g => Sum.inr 2
  invFun
    | Sum.inl e => .old e
    | Sum.inr ⟨0, _⟩ => .sX_r
    | Sum.inr ⟨1, _⟩ => .sX_g
    | Sum.inr ⟨2, _⟩ => .sY_g
  left_inv e := by cases e <;> rfl
  right_inv x := by
    rcases x with e | i
    · rfl
    · fin_cases i <;> rfl

instance : Fintype DelEdge := Fintype.ofEquiv (Edge ⊕ Fin 3) DelEdge.equivSum.symm

def rerouteVertexSrc : Vertex → AugVertex
  | .src .X => .rNode
  | .src s => .src s
  | .pNode e => .pNode e
  | .qNode e => .qNode e
  | .sink t => .sink t

def liftVertexDst : Vertex → AugVertex
  | .src s => .src s
  | .pNode e => .pNode e
  | .qNode e => .qNode e
  | .sink t => .sink t

def delEdgeSrc : DelEdge → AugVertex
  | .old e => rerouteVertexSrc (edgeSrc e)
  | .sX_r => .src .X
  | .sX_g => .src .X
  | .sY_g => .src .Y

def delEdgeDst : DelEdge → AugVertex
  | .old e => liftVertexDst (edgeDst e)
  | .sX_r => .rNode
  | .sX_g => .gNode
  | .sY_g => .gNode

def delEdgeCap : DelEdge → ℕ
  | .old e => edgeCap e
  | .sX_r => 12
  | .sX_g => 12
  | .sY_g => 12

inductive AugEdge : Type
  | ofDel (e : DelEdge)
  | g_r
  deriving DecidableEq, Repr

def AugEdge.equivSum : AugEdge ≃ DelEdge ⊕ Unit where
  toFun
    | .ofDel e => Sum.inl e
    | .g_r => Sum.inr ()
  invFun
    | Sum.inl e => .ofDel e
    | Sum.inr () => .g_r
  left_inv e := by cases e <;> rfl
  right_inv x := by rcases x with e | ⟨⟩ <;> rfl

instance : Fintype AugEdge := Fintype.ofEquiv (DelEdge ⊕ Unit) AugEdge.equivSum.symm

def augEdgeSrc : AugEdge → AugVertex
  | .ofDel e => delEdgeSrc e
  | .g_r => .gNode

def augEdgeDst : AugEdge → AugVertex
  | .ofDel e => delEdgeDst e
  | .g_r => .rNode

inductive AugDirPath : AugVertex → AugVertex → ℕ → Prop
  | nil (v : AugVertex) : AugDirPath v v 0
  | cons {u v w : AugVertex} {k : ℕ} (e : AugEdge) (hs : augEdgeSrc e = u) (hd : augEdgeDst e = v)
      (rest : AugDirPath v w k) : AugDirPath u w (k + 1)

inductive DelDirPath : AugVertex → AugVertex → ℕ → Prop
  | nil (v : AugVertex) : DelDirPath v v 0
  | cons {u v w : AugVertex} {k : ℕ} (e : DelEdge) (hs : delEdgeSrc e = u) (hd : delEdgeDst e = v)
      (rest : DelDirPath v w k) : DelDirPath u w (k + 1)

/-! ### Operational Model on $G_{\mathrm{del}}$ and $G_{\mathrm{aug}}(\delta)$ -/

abbrev DelInEdge (v : AugVertex) : Type := {e : DelEdge // delEdgeDst e = v}

def DelVertexInput (M : Source → Type) (Alp : DelEdge → Type) : AugVertex → Type
  | .src s => M s
  | v => (e : DelInEdge v) → Alp e.1

structure DelNetworkCode (n : ℕ) where
  M : Source → Type
  instFinM : ∀ s, Fintype (M s)
  instNeM : ∀ s, Nonempty (M s)
  Alp : DelEdge → Type
  instFinAlp : ∀ e, Fintype (Alp e)
  cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ (n * delEdgeCap e)
  enc : ∀ e : DelEdge, DelVertexInput M Alp (delEdgeSrc e) → Alp e
  dec : ∀ t : Sink, DelVertexInput M Alp (.sink t) → SinkDemand M t

def evalDelBn {n : ℕ} (code : DelNetworkCode n) (msg : ∀ s, code.M s) :
    (E : Bottleneck) → code.Alp (.old (bnEdge E)) :=
  let rIn : DelVertexInput code.M code.Alp .rNode := fun ⟨e', he'⟩ =>
    match e', he' with
    | .sX_r, _ => code.enc .sX_r (msg .X)
  fun
  | .A => code.enc (.old .bnA) (fun ⟨e, he⟩ =>
      match e, he with
      | .old .sC_pA, _ => code.enc (.old .sC_pA) (msg .C)
      | .old .sX_pA, _ => code.enc (.old .sX_pA) rIn)
  | .B => code.enc (.old .bnB) (fun ⟨e, he⟩ =>
      match e, he with
      | .old .sC_pB, _ => code.enc (.old .sC_pB) (msg .C)
      | .old .sY_pB, _ => code.enc (.old .sY_pB) (msg .Y))
  | .U => code.enc (.old .bnU) (fun ⟨e, he⟩ =>
      match e, he with
      | .old .sC_pU, _ => code.enc (.old .sC_pU) (msg .C)
      | .old .sX_pU, _ => code.enc (.old .sX_pU) rIn
      | .old .sY_pU, _ => code.enc (.old .sY_pU) (msg .Y))
  | .V => code.enc (.old .bnV) (fun ⟨e, he⟩ =>
      match e, he with
      | .old .sX_pV, _ => code.enc (.old .sX_pV) rIn
      | .old .sY_pV, _ => code.enc (.old .sY_pV) (msg .Y))
  | .W => code.enc (.old .bnW) (fun ⟨e, he⟩ =>
      match e, he with
      | .old .sC_pW, _ => code.enc (.old .sC_pW) (msg .C)
      | .old .sX_pW, _ => code.enc (.old .sX_pW) rIn
      | .old .sY_pW, _ => code.enc (.old .sY_pW) (msg .Y)
      | .old .sK_pW, _ => code.enc (.old .sK_pW) (msg .K))

def evalDelEdge {n : ℕ} (code : DelNetworkCode n) (msg : ∀ s, code.M s) :
    (e : DelEdge) → code.Alp e :=
  let rIn : DelVertexInput code.M code.Alp .rNode := fun ⟨e', he'⟩ =>
    match e', he' with
    | .sX_r, _ => code.enc .sX_r (msg .X)
  fun
  | .sX_r => code.enc .sX_r (msg .X)
  | .sX_g => code.enc .sX_g (msg .X)
  | .sY_g => code.enc .sY_g (msg .Y)
  | .old .sC_pA => code.enc (.old .sC_pA) (msg .C)
  | .old .sX_pA => code.enc (.old .sX_pA) rIn
  | .old .sC_pB => code.enc (.old .sC_pB) (msg .C)
  | .old .sY_pB => code.enc (.old .sY_pB) (msg .Y)
  | .old .sC_pU => code.enc (.old .sC_pU) (msg .C)
  | .old .sX_pU => code.enc (.old .sX_pU) rIn
  | .old .sY_pU => code.enc (.old .sY_pU) (msg .Y)
  | .old .sX_pV => code.enc (.old .sX_pV) rIn
  | .old .sY_pV => code.enc (.old .sY_pV) (msg .Y)
  | .old .sC_pW => code.enc (.old .sC_pW) (msg .C)
  | .old .sX_pW => code.enc (.old .sX_pW) rIn
  | .old .sY_pW => code.enc (.old .sY_pW) (msg .Y)
  | .old .sK_pW => code.enc (.old .sK_pW) (msg .K)
  | .old .bnA => evalDelBn code msg .A
  | .old .bnB => evalDelBn code msg .B
  | .old .bnU => evalDelBn code msg .U
  | .old .bnV => evalDelBn code msg .V
  | .old .bnW => evalDelBn code msg .W
  | .old .qA_T => code.enc (.old .qA_T) (fun ⟨e, he⟩ => match e, he with | .old .bnA, _ => evalDelBn code msg .A)
  | .old .qB_T => code.enc (.old .qB_T) (fun ⟨e, he⟩ => match e, he with | .old .bnB, _ => evalDelBn code msg .B)
  | .old .qW_TX => code.enc (.old .qW_TX) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qW_TY => code.enc (.old .qW_TY) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qW_TC => code.enc (.old .qW_TC) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qW_LA => code.enc (.old .qW_LA) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qA_LA => code.enc (.old .qA_LA) (fun ⟨e, he⟩ => match e, he with | .old .bnA, _ => evalDelBn code msg .A)
  | .old .qU_LA => code.enc (.old .qU_LA) (fun ⟨e, he⟩ => match e, he with | .old .bnU, _ => evalDelBn code msg .U)
  | .old .qW_LB => code.enc (.old .qW_LB) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qB_LB => code.enc (.old .qB_LB) (fun ⟨e, he⟩ => match e, he with | .old .bnB, _ => evalDelBn code msg .B)
  | .old .qU_LB => code.enc (.old .qU_LB) (fun ⟨e, he⟩ => match e, he with | .old .bnU, _ => evalDelBn code msg .U)
  | .old .qW_LC => code.enc (.old .qW_LC) (fun ⟨e, he⟩ => match e, he with | .old .bnW, _ => evalDelBn code msg .W)
  | .old .qV_LC => code.enc (.old .qV_LC) (fun ⟨e, he⟩ => match e, he with | .old .bnV, _ => evalDelBn code msg .V)
  | .old .sC_TX => code.enc (.old .sC_TX) (msg .C)
  | .old .sY_TX => code.enc (.old .sY_TX) (msg .Y)
  | .old .sK_TX => code.enc (.old .sK_TX) (msg .K)
  | .old .sC_TY => code.enc (.old .sC_TY) (msg .C)
  | .old .sX_TY => code.enc (.old .sX_TY) rIn
  | .old .sK_TY => code.enc (.old .sK_TY) (msg .K)
  | .old .sX_TC => code.enc (.old .sX_TC) rIn
  | .old .sY_TC => code.enc (.old .sY_TC) (msg .Y)
  | .old .sK_TC => code.enc (.old .sK_TC) (msg .K)
  | .old .sC_LC => code.enc (.old .sC_LC) (msg .C)

def evalDelSink {n : ℕ} (code : DelNetworkCode n) (t : Sink) (msg : ∀ s, code.M s) :
    SinkDemand code.M t :=
  code.dec t (fun e => evalDelEdge code msg e.1)

def IsDelZeroError {n : ℕ} (code : DelNetworkCode n) : Prop :=
  ∀ msg : ∀ s, code.M s, ∀ t : Sink, evalDelSink code t msg = trueDemand msg t

noncomputable def delCodeRate (n : ℕ) (code : DelNetworkCode n) : Source → ℝ :=
  fun s => Real.logb 2 (@Fintype.card (code.M s) (code.instFinM s) : ℝ) / (n : ℝ)

def DelZeroErrorRegion : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, DelNetworkCode (n k)),
      (∀ k, IsDelZeroError (codes k)) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ delCodeRate (n k) (codes k) s}

def delCodeError {n : ℕ} (code : DelNetworkCode n) (msg : ∀ s, code.M s) : Prop :=
  ∃ t : Sink, evalDelSink code t msg ≠ trueDemand msg t

noncomputable def delAvgError {n : ℕ} (code : DelNetworkCode n) : ℝ :=
  letI : ∀ s, Fintype (code.M s) := code.instFinM
  letI : DecidablePred (delCodeError code) := Classical.decPred _
  ((Finset.univ.filter (delCodeError code)).card : ℝ) /
    (Fintype.card (∀ s, code.M s) : ℝ)

def DelVanishingErrorRegion : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, DelNetworkCode (n k)),
      Filter.Tendsto (fun k => delAvgError (codes k)) Filter.atTop (nhds 0) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ delCodeRate (n k) (codes k) s}

abbrev AugInEdge (v : AugVertex) : Type := {e : AugEdge // augEdgeDst e = v}

def AugVertexInput (M : Source → Type) (Alp : AugEdge → Type) : AugVertex → Type
  | .src s => M s
  | v => (e : AugInEdge v) → Alp e.1

structure AugNetworkCode (δ : ℝ) (n : ℕ) where
  M : Source → Type
  instFinM : ∀ s, Fintype (M s)
  instNeM : ∀ s, Nonempty (M s)
  Alp : AugEdge → Type
  instFinAlp : ∀ e, Fintype (Alp e)
  cap_del_ok : ∀ e : DelEdge, @Fintype.card (Alp (.ofDel e)) (instFinAlp (.ofDel e)) ≤ 2 ^ (n * delEdgeCap e)
  cap_helper_ok : (@Fintype.card (Alp .g_r) (instFinAlp .g_r) : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ))
  enc : ∀ e : AugEdge, AugVertexInput M Alp (augEdgeSrc e) → Alp e
  dec : ∀ t : Sink, AugVertexInput M Alp (.sink t) → SinkDemand M t

def evalAugRIn {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (msg : ∀ s, code.M s) :
    AugVertexInput code.M code.Alp .rNode :=
  let gIn : AugVertexInput code.M code.Alp .gNode := fun ⟨e, he⟩ =>
    match e, he with
    | .ofDel .sX_g, _ => code.enc (.ofDel .sX_g) (msg .X)
    | .ofDel .sY_g, _ => code.enc (.ofDel .sY_g) (msg .Y)
  fun ⟨e, he⟩ =>
    match e, he with
    | .ofDel .sX_r, _ => code.enc (.ofDel .sX_r) (msg .X)
    | .g_r, _ => code.enc .g_r gIn

def evalAugBn {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (msg : ∀ s, code.M s) :
    (E : Bottleneck) → code.Alp (.ofDel (.old (bnEdge E))) :=
  let rIn := evalAugRIn code msg
  fun
  | .A => code.enc (.ofDel (.old .bnA)) (fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel (.old .sC_pA), _ => code.enc (.ofDel (.old .sC_pA)) (msg .C)
      | .ofDel (.old .sX_pA), _ => code.enc (.ofDel (.old .sX_pA)) rIn)
  | .B => code.enc (.ofDel (.old .bnB)) (fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel (.old .sC_pB), _ => code.enc (.ofDel (.old .sC_pB)) (msg .C)
      | .ofDel (.old .sY_pB), _ => code.enc (.ofDel (.old .sY_pB)) (msg .Y))
  | .U => code.enc (.ofDel (.old .bnU)) (fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel (.old .sC_pU), _ => code.enc (.ofDel (.old .sC_pU)) (msg .C)
      | .ofDel (.old .sX_pU), _ => code.enc (.ofDel (.old .sX_pU)) rIn
      | .ofDel (.old .sY_pU), _ => code.enc (.ofDel (.old .sY_pU)) (msg .Y))
  | .V => code.enc (.ofDel (.old .bnV)) (fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel (.old .sX_pV), _ => code.enc (.ofDel (.old .sX_pV)) rIn
      | .ofDel (.old .sY_pV), _ => code.enc (.ofDel (.old .sY_pV)) (msg .Y))
  | .W => code.enc (.ofDel (.old .bnW)) (fun ⟨e, he⟩ =>
      match e, he with
      | .ofDel (.old .sC_pW), _ => code.enc (.ofDel (.old .sC_pW)) (msg .C)
      | .ofDel (.old .sX_pW), _ => code.enc (.ofDel (.old .sX_pW)) rIn
      | .ofDel (.old .sY_pW), _ => code.enc (.ofDel (.old .sY_pW)) (msg .Y)
      | .ofDel (.old .sK_pW), _ => code.enc (.ofDel (.old .sK_pW)) (msg .K))

def evalAugEdge {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (msg : ∀ s, code.M s) :
    (e : AugEdge) → code.Alp e :=
  let gIn : AugVertexInput code.M code.Alp .gNode := fun ⟨e, he⟩ =>
    match e, he with
    | .ofDel .sX_g, _ => code.enc (.ofDel .sX_g) (msg .X)
    | .ofDel .sY_g, _ => code.enc (.ofDel .sY_g) (msg .Y)
  let rIn := evalAugRIn code msg
  fun
  | .g_r => code.enc .g_r gIn
  | .ofDel .sX_r => code.enc (.ofDel .sX_r) (msg .X)
  | .ofDel .sX_g => code.enc (.ofDel .sX_g) (msg .X)
  | .ofDel .sY_g => code.enc (.ofDel .sY_g) (msg .Y)
  | .ofDel (.old .sC_pA) => code.enc (.ofDel (.old .sC_pA)) (msg .C)
  | .ofDel (.old .sX_pA) => code.enc (.ofDel (.old .sX_pA)) rIn
  | .ofDel (.old .sC_pB) => code.enc (.ofDel (.old .sC_pB)) (msg .C)
  | .ofDel (.old .sY_pB) => code.enc (.ofDel (.old .sY_pB)) (msg .Y)
  | .ofDel (.old .sC_pU) => code.enc (.ofDel (.old .sC_pU)) (msg .C)
  | .ofDel (.old .sX_pU) => code.enc (.ofDel (.old .sX_pU)) rIn
  | .ofDel (.old .sY_pU) => code.enc (.ofDel (.old .sY_pU)) (msg .Y)
  | .ofDel (.old .sX_pV) => code.enc (.ofDel (.old .sX_pV)) rIn
  | .ofDel (.old .sY_pV) => code.enc (.ofDel (.old .sY_pV)) (msg .Y)
  | .ofDel (.old .sC_pW) => code.enc (.ofDel (.old .sC_pW)) (msg .C)
  | .ofDel (.old .sX_pW) => code.enc (.ofDel (.old .sX_pW)) rIn
  | .ofDel (.old .sY_pW) => code.enc (.ofDel (.old .sY_pW)) (msg .Y)
  | .ofDel (.old .sK_pW) => code.enc (.ofDel (.old .sK_pW)) (msg .K)
  | .ofDel (.old .bnA) => evalAugBn code msg .A
  | .ofDel (.old .bnB) => evalAugBn code msg .B
  | .ofDel (.old .bnU) => evalAugBn code msg .U
  | .ofDel (.old .bnV) => evalAugBn code msg .V
  | .ofDel (.old .bnW) => evalAugBn code msg .W
  | .ofDel (.old .qA_T) => code.enc (.ofDel (.old .qA_T)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnA), _ => evalAugBn code msg .A)
  | .ofDel (.old .qB_T) => code.enc (.ofDel (.old .qB_T)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnB), _ => evalAugBn code msg .B)
  | .ofDel (.old .qW_TX) => code.enc (.ofDel (.old .qW_TX)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qW_TY) => code.enc (.ofDel (.old .qW_TY)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qW_TC) => code.enc (.ofDel (.old .qW_TC)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qW_LA) => code.enc (.ofDel (.old .qW_LA)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qA_LA) => code.enc (.ofDel (.old .qA_LA)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnA), _ => evalAugBn code msg .A)
  | .ofDel (.old .qU_LA) => code.enc (.ofDel (.old .qU_LA)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnU), _ => evalAugBn code msg .U)
  | .ofDel (.old .qW_LB) => code.enc (.ofDel (.old .qW_LB)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qB_LB) => code.enc (.ofDel (.old .qB_LB)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnB), _ => evalAugBn code msg .B)
  | .ofDel (.old .qU_LB) => code.enc (.ofDel (.old .qU_LB)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnU), _ => evalAugBn code msg .U)
  | .ofDel (.old .qW_LC) => code.enc (.ofDel (.old .qW_LC)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnW), _ => evalAugBn code msg .W)
  | .ofDel (.old .qV_LC) => code.enc (.ofDel (.old .qV_LC)) (fun ⟨e, he⟩ => match e, he with | .ofDel (.old .bnV), _ => evalAugBn code msg .V)
  | .ofDel (.old .sC_TX) => code.enc (.ofDel (.old .sC_TX)) (msg .C)
  | .ofDel (.old .sY_TX) => code.enc (.ofDel (.old .sY_TX)) (msg .Y)
  | .ofDel (.old .sK_TX) => code.enc (.ofDel (.old .sK_TX)) (msg .K)
  | .ofDel (.old .sC_TY) => code.enc (.ofDel (.old .sC_TY)) (msg .C)
  | .ofDel (.old .sX_TY) => code.enc (.ofDel (.old .sX_TY)) rIn
  | .ofDel (.old .sK_TY) => code.enc (.ofDel (.old .sK_TY)) (msg .K)
  | .ofDel (.old .sX_TC) => code.enc (.ofDel (.old .sX_TC)) rIn
  | .ofDel (.old .sY_TC) => code.enc (.ofDel (.old .sY_TC)) (msg .Y)
  | .ofDel (.old .sK_TC) => code.enc (.ofDel (.old .sK_TC)) (msg .K)
  | .ofDel (.old .sC_LC) => code.enc (.ofDel (.old .sC_LC)) (msg .C)

def evalAugSink {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (t : Sink) (msg : ∀ s, code.M s) :
    SinkDemand code.M t :=
  code.dec t (fun e => evalAugEdge code msg e.1)

def IsAugZeroError {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) : Prop :=
  ∀ msg : ∀ s, code.M s, ∀ t : Sink, evalAugSink code t msg = trueDemand msg t

noncomputable def augCodeRate {δ : ℝ} (n : ℕ) (code : AugNetworkCode δ n) : Source → ℝ :=
  fun s => Real.logb 2 (@Fintype.card (code.M s) (code.instFinM s) : ℝ) / (n : ℝ)

def AugZeroErrorRegion (δ : ℝ) : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, AugNetworkCode δ (n k)),
      (∀ k, IsAugZeroError (codes k)) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ augCodeRate (n k) (codes k) s}

def augCodeError {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) (msg : ∀ s, code.M s) : Prop :=
  ∃ t : Sink, evalAugSink code t msg ≠ trueDemand msg t

noncomputable def augAvgError {δ : ℝ} {n : ℕ} (code : AugNetworkCode δ n) : ℝ :=
  letI : ∀ s, Fintype (code.M s) := code.instFinM
  letI : DecidablePred (augCodeError code) := Classical.decPred _
  ((Finset.univ.filter (augCodeError code)).card : ℝ) /
    (Fintype.card (∀ s, code.M s) : ℝ)

def AugVanishingErrorRegion (δ : ℝ) : Set (Source → ℝ) :=
  closure {r | (∀ s : Source, 0 ≤ r s) ∧
    ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, AugNetworkCode δ (n k)),
      Filter.Tendsto (fun k => augAvgError (codes k)) Filter.atTop (nhds 0) ∧
      ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ augCodeRate (n k) (codes k) s}

end ZeroErrorNetCoding93.SpecDefs
