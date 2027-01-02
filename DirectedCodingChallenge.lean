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
namespace DirectedCoding.Network.SpecDefs
inductive Source : Type | C | X | Y | K deriving DecidableEq, Repr
def Source.toFin : Source → Fin 4 | .C => 0 | .X => 1 | .Y => 2 | .K => 3
def Source.ofFin : Fin 4 → Source | ⟨0, _⟩ => .C | ⟨1, _⟩ => .X | ⟨2, _⟩ => .Y | ⟨3, _⟩ => .K
theorem Source.equivFin_left_inv (s : Source) : Source.ofFin (Source.toFin s) = s := by sorry
theorem Source.equivFin_right_inv (i : Fin 4) : Source.toFin (Source.ofFin i) = i := by sorry
def Source.equivFin : Source ≃ Fin 4 := { toFun := Source.toFin, invFun := Source.ofFin, left_inv := Source.equivFin_left_inv, right_inv := Source.equivFin_right_inv }
instance : Fintype Source := Fintype.ofEquiv (Fin 4) Source.equivFin.symm
inductive Bottleneck : Type | A | B | U | V | W deriving DecidableEq, Repr
inductive Sink : Type | T | T_X | T_Y | T_C | L_A | L_B | L_C deriving DecidableEq, Repr
inductive Vertex : Type | src (s : Source) | pNode (e : Bottleneck) | qNode (e : Bottleneck) | sink (t : Sink) deriving DecidableEq, Repr
def Vertex.equivSum : Vertex ≃ Source ⊕ Bottleneck ⊕ Bottleneck ⊕ Sink where
 toFun | .src s => Sum.inl s | .pNode e => Sum.inr (Sum.inl e) | .qNode e => Sum.inr (Sum.inr (Sum.inl e)) | .sink t => Sum.inr (Sum.inr (Sum.inr t))
 invFun | Sum.inl s => .src s | Sum.inr (Sum.inl e) => .pNode e | Sum.inr (Sum.inr (Sum.inl e)) => .qNode e | Sum.inr (Sum.inr (Sum.inr t)) => .sink t
 left_inv v := by cases v <;> rfl
 right_inv x := by rcases x with s | e | e | t <;> rfl
def srcCap : Source → ℕ | .C => 24 | .X => 12 | .Y => 12 | .K => 24
def bnCap : Bottleneck → ℕ | .A => 26 | .B => 24 | .U => 12 | .V => 21 | .W => 24
inductive Edge : Type
 | sC_pA | sX_pA | sC_pB | sY_pB | sC_pU | sX_pU | sY_pU | sX_pV | sY_pV | sC_pW | sX_pW | sY_pW | sK_pW | bnA | bnB | bnU | bnV | bnW
 | qA_T | qB_T | qW_TX | qW_TY | qW_TC | qW_LA | qA_LA | qU_LA | qW_LB | qB_LB | qU_LB | qW_LC | qV_LC
 | sC_TX | sY_TX | sK_TX | sC_TY | sX_TY | sK_TY | sX_TC | sY_TC | sK_TC | sC_LC deriving DecidableEq, Repr
def edgeSrc : Edge → Vertex
 | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => .src .C | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => .src .X
 | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => .src .Y | .sK_pW | .sK_TX | .sK_TY | .sK_TC => .src .K
 | .bnA => .pNode .A | .bnB => .pNode .B | .bnU => .pNode .U | .bnV => .pNode .V | .bnW => .pNode .W
 | .qA_T | .qA_LA => .qNode .A | .qB_T | .qB_LB => .qNode .B | .qU_LA | .qU_LB => .qNode .U | .qV_LC => .qNode .V
 | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => .qNode .W
def edgeDst : Edge → Vertex
 | .sC_pA | .sX_pA => .pNode .A | .sC_pB | .sY_pB => .pNode .B | .sC_pU | .sX_pU | .sY_pU => .pNode .U | .sX_pV | .sY_pV => .pNode .V
 | .sC_pW | .sX_pW | .sY_pW | .sK_pW => .pNode .W | .bnA => .qNode .A | .bnB => .qNode .B | .bnU => .qNode .U | .bnV => .qNode .V | .bnW => .qNode .W
 | .qA_T | .qB_T => .sink .T | .qW_TX | .sC_TX | .sY_TX | .sK_TX => .sink .T_X | .qW_TY | .sC_TY | .sX_TY | .sK_TY => .sink .T_Y | .qW_TC | .sX_TC | .sY_TC | .sK_TC => .sink .T_C
 | .qW_LA | .qA_LA | .qU_LA => .sink .L_A | .qW_LB | .qB_LB | .qU_LB => .sink .L_B | .qW_LC | .qV_LC | .sC_LC => .sink .L_C
def edgeCap : Edge → ℕ
 | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => srcCap .C | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => srcCap .X
 | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => srcCap .Y | .sK_pW | .sK_TX | .sK_TY | .sK_TC => srcCap .K
 | .bnA | .qA_T | .qA_LA => bnCap .A | .bnB | .qB_T | .qB_LB => bnCap .B | .bnU | .qU_LA | .qU_LB => bnCap .U
 | .bnV | .qV_LC => bnCap .V | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => bnCap .W
def bnEdge : Bottleneck → Edge | .A => .bnA | .B => .bnB | .U => .bnU | .V => .bnV | .W => .bnW
inductive DirPath : Vertex → Vertex → ℕ → Prop | nil (v : Vertex) : DirPath v v 0 | cons {u v w : Vertex} {k : ℕ} (e : Edge) (hs : edgeSrc e = u) (hd : edgeDst e = v) (rest : DirPath v w k) : DirPath u w (k + 1)
abbrev InEdge (v : Vertex) : Type := {e : Edge // edgeDst e = v}
def VertexInput (M : Source → Type) (Alp : Edge → Type) : Vertex → Type | .src s => M s | v => (e : InEdge v) → Alp e.1
def SinkDemand (M : Source → Type) : Sink → Type
 | .T => M .C × M .X × M .Y | .T_X => M .X | .T_Y => M .Y | .T_C => M .C | .L_A => M .K | .L_B => M .K | .L_C => M .K
def trueDemand {M : Source → Type} (m : ∀ s, M s) : (t : Sink) → SinkDemand M t
 | .T => (m .C, m .X, m .Y) | .T_X => m .X | .T_Y => m .Y | .T_C => m .C | .L_A => m .K | .L_B => m .K | .L_C => m .K
structure NetworkCode (n : ℕ) where
 M : Source → Type
 instFinM : ∀ s, Fintype (M s)
 instNeM : ∀ s, Nonempty (M s)
 Alp : Edge → Type
 instFinAlp : ∀ e, Fintype (Alp e)
 cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ (n * edgeCap e)
 enc : ∀ e : Edge, VertexInput M Alp (edgeSrc e) → Alp e
 dec : ∀ t : Sink, VertexInput M Alp (Vertex.sink t) → SinkDemand M t
def evalBn {n : ℕ} (d : NetworkCode n) (m : ∀ s, d.M s) : (E : Bottleneck) → d.Alp (bnEdge E)
 | .A => d.enc .bnA (fun ⟨e, h⟩ => match e, h with | .sC_pA, _ => d.enc .sC_pA (m .C) | .sX_pA, _ => d.enc .sX_pA (m .X)) | .B => d.enc .bnB (fun ⟨e, h⟩ => match e, h with | .sC_pB, _ => d.enc .sC_pB (m .C) | .sY_pB, _ => d.enc .sY_pB (m .Y))
 | .U => d.enc .bnU (fun ⟨e, h⟩ => match e, h with | .sC_pU, _ => d.enc .sC_pU (m .C) | .sX_pU, _ => d.enc .sX_pU (m .X) | .sY_pU, _ => d.enc .sY_pU (m .Y)) | .V => d.enc .bnV (fun ⟨e, h⟩ => match e, h with | .sX_pV, _ => d.enc .sX_pV (m .X) | .sY_pV, _ => d.enc .sY_pV (m .Y))
 | .W => d.enc .bnW (fun ⟨e, h⟩ => match e, h with | .sC_pW, _ => d.enc .sC_pW (m .C) | .sX_pW, _ => d.enc .sX_pW (m .X) | .sY_pW, _ => d.enc .sY_pW (m .Y) | .sK_pW, _ => d.enc .sK_pW (m .K))
def evalEdge {n : ℕ} (d : NetworkCode n) (m : ∀ s, d.M s) : (e : Edge) → d.Alp e
 | .sC_pA => d.enc .sC_pA (m .C) | .sX_pA => d.enc .sX_pA (m .X) | .sC_pB => d.enc .sC_pB (m .C) | .sY_pB => d.enc .sY_pB (m .Y) | .sC_pU => d.enc .sC_pU (m .C) | .sX_pU => d.enc .sX_pU (m .X) | .sY_pU => d.enc .sY_pU (m .Y) | .sX_pV => d.enc .sX_pV (m .X) | .sY_pV => d.enc .sY_pV (m .Y) | .sC_pW => d.enc .sC_pW (m .C) | .sX_pW => d.enc .sX_pW (m .X) | .sY_pW => d.enc .sY_pW (m .Y) | .sK_pW => d.enc .sK_pW (m .K)
 | .bnA => evalBn d m .A | .bnB => evalBn d m .B | .bnU => evalBn d m .U | .bnV => evalBn d m .V | .bnW => evalBn d m .W | .qA_T => d.enc .qA_T (fun ⟨e, h⟩ => match e, h with | .bnA, _ => evalBn d m .A) | .qB_T => d.enc .qB_T (fun ⟨e, h⟩ => match e, h with | .bnB, _ => evalBn d m .B) | .qW_TX => d.enc .qW_TX (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W) | .qW_TY => d.enc .qW_TY (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W)
 | .qW_TC => d.enc .qW_TC (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W) | .qW_LA => d.enc .qW_LA (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W) | .qA_LA => d.enc .qA_LA (fun ⟨e, h⟩ => match e, h with | .bnA, _ => evalBn d m .A) | .qU_LA => d.enc .qU_LA (fun ⟨e, h⟩ => match e, h with | .bnU, _ => evalBn d m .U) | .qW_LB => d.enc .qW_LB (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W) | .qB_LB => d.enc .qB_LB (fun ⟨e, h⟩ => match e, h with | .bnB, _ => evalBn d m .B)
 | .qU_LB => d.enc .qU_LB (fun ⟨e, h⟩ => match e, h with | .bnU, _ => evalBn d m .U) | .qW_LC => d.enc .qW_LC (fun ⟨e, h⟩ => match e, h with | .bnW, _ => evalBn d m .W) | .qV_LC => d.enc .qV_LC (fun ⟨e, h⟩ => match e, h with | .bnV, _ => evalBn d m .V) | .sC_TX => d.enc .sC_TX (m .C) | .sY_TX => d.enc .sY_TX (m .Y) | .sK_TX => d.enc .sK_TX (m .K) | .sC_TY => d.enc .sC_TY (m .C) | .sX_TY => d.enc .sX_TY (m .X) | .sK_TY => d.enc .sK_TY (m .K) | .sX_TC => d.enc .sX_TC (m .X) | .sY_TC => d.enc .sY_TC (m .Y) | .sK_TC => d.enc .sK_TC (m .K) | .sC_LC => d.enc .sC_LC (m .C)
def evalSink {n : ℕ} (d : NetworkCode n) (t : Sink) (m : ∀ s, d.M s) : SinkDemand d.M t := d.dec t (fun e => evalEdge d m e.1)
def codeError {n : ℕ} (d : NetworkCode n) (m : ∀ s, d.M s) : Prop := ∃ t : Sink, evalSink d t m ≠ trueDemand m t
def IsZeroError {n : ℕ} (d : NetworkCode n) : Prop := ∀ m : ∀ s, d.M s, ¬ codeError d m
noncomputable def avgError {n : ℕ} (d : NetworkCode n) : ℝ := letI : ∀ s, Fintype (d.M s) := d.instFinM;
 letI : DecidablePred (codeError d) := Classical.decPred _; ((Finset.univ.filter (codeError d)).card : ℝ) / (Fintype.card (∀ s, d.M s) : ℝ)
noncomputable def bnImageCard {n : ℕ} (d : NetworkCode n) (E : Bottleneck) : ℕ := letI : ∀ s, Fintype (d.M s) := d.instFinM;
 letI : DecidableEq (d.Alp (bnEdge E)) := Classical.decEq _; (Finset.univ.image (fun m : ∀ s, d.M s => evalBn d m E)).card
noncomputable def codeRate (n : ℕ) (d : NetworkCode n) : Source → ℝ := fun s => Real.logb ((2:ℕ):ℝ) (@Fintype.card (d.M s) (d.instFinM s) : ℝ) / (n : ℝ)
def bVec : Source → ℝ := fun s => (srcCap s : ℝ)
def fWeight : Source → ℝ | .C => ((2:ℕ):ℝ) | .X => ((2:ℕ):ℝ) | .Y => ((2:ℕ):ℝ) | .K => ((3:ℕ):ℝ)
def F_lin (r : Source → ℝ) : ℝ := ∑ s : Source, fWeight s * r s
def BoxB : Set (Source → ℝ) := {r | ∀ s : Source, 0 ≤ r s ∧ r s ≤ bVec s}
def ZeroErrorPolytope : Set (Source → ℝ) := BoxB ∩ {r | F_lin r ≤ ((167:ℕ):ℝ)}
def IsSupportedZeroError (r : Source → ℝ) : Prop := (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, NetworkCode (n k)), (∀ k, IsZeroError (codes k)) ∧ ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ codeRate (n k) (codes k) s
def IsSupportedVanishingError (r : Source → ℝ) : Prop := (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, NetworkCode (n k)), Filter.Tendsto (fun k => avgError (codes k)) Filter.atTop (nhds 0) ∧
 ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ codeRate (n k) (codes k) s
def ZeroErrorRegion : Set (Source → ℝ) := closure {r | IsSupportedZeroError r}
def VanishingErrorRegion : Set (Source → ℝ) := closure {r | IsSupportedVanishingError r}
abbrev GF8 : Type := Fin 3 → ZMod 2
abbrev SyndromeMatrix (n : ℕ) : Type := Matrix (Fin (2 * n)) (Fin (4 * n) × Fin 3) (ZMod 2)
def syndromeGoodOn {n : ℕ} (H : SyndromeMatrix n) (E : Finset (Fin (4 * n))) : Prop :=
 ∀ v : Fin (4 * n) → GF8, (∀ i, i ∉ E → v i = 0) → H.mulVec (Function.uncurry v) = 0 → v = 0
def coincidenceSet {n : ℕ} (x y : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) := Finset.univ.filter (fun i => x i = y i)
def zeroSet {n : ℕ} (z : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) := Finset.univ.filter (fun i => z i = 0)
noncomputable def syndromeFailFrac {n : ℕ} (H : SyndromeMatrix n) : ℝ :=
 letI : DecidablePred (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2)) := Classical.decPred _
 ((Finset.univ.filter (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) / (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)
inductive AugVertex : Type | src (s : Source) | gNode | rNode | pNode (e : Bottleneck) | qNode (e : Bottleneck) | sink (t : Sink) deriving DecidableEq, Repr
def augVertexLayer : AugVertex → ℕ | .src _ => 0 | .gNode => 1 | .rNode => 2 | .pNode _ => 3 | .qNode _ => 4 | .sink _ => 5
inductive DelEdge : Type | old (e : Edge) | sX_r | sX_g | sY_g deriving DecidableEq, Repr
def rerouteVertexSrc : Vertex → AugVertex | .src .X => .rNode | .src s => .src s | .pNode e => .pNode e | .qNode e => .qNode e | .sink t => .sink t
def liftVertexDst : Vertex → AugVertex | .src s => .src s | .pNode e => .pNode e | .qNode e => .qNode e | .sink t => .sink t
def delEdgeSrc : DelEdge → AugVertex | .old e => rerouteVertexSrc (edgeSrc e) | .sX_r => .src .X | .sX_g => .src .X | .sY_g => .src .Y
def delEdgeDst : DelEdge → AugVertex | .old e => liftVertexDst (edgeDst e) | .sX_r => .rNode | .sX_g => .gNode | .sY_g => .gNode
def delEdgeCap : DelEdge → ℕ | .old e => edgeCap e | .sX_r => 12 | .sX_g => 12 | .sY_g => 12
inductive AugEdge : Type | ofDel (e : DelEdge) | g_r deriving DecidableEq, Repr
def augEdgeSrc : AugEdge → AugVertex | .ofDel e => delEdgeSrc e | .g_r => .gNode
def augEdgeDst : AugEdge → AugVertex | .ofDel e => delEdgeDst e | .g_r => .rNode
inductive AugDirPath : AugVertex → AugVertex → ℕ → Prop | nil (v : AugVertex) : AugDirPath v v 0 | cons {u v w : AugVertex} {k : ℕ} (e : AugEdge) (hs : augEdgeSrc e = u) (hd : augEdgeDst e = v) (rest : AugDirPath v w k) : AugDirPath u w (k + 1)
inductive DelDirPath : AugVertex → AugVertex → ℕ → Prop | nil (v : AugVertex) : DelDirPath v v 0 | cons {u v w : AugVertex} {k : ℕ} (e : DelEdge) (hs : delEdgeSrc e = u) (hd : delEdgeDst e = v) (rest : DelDirPath v w k) : DelDirPath u w (k + 1)
abbrev DelInEdge (v : AugVertex) : Type := {e : DelEdge // delEdgeDst e = v}
def DelVertexInput (M : Source → Type) (Alp : DelEdge → Type) : AugVertex → Type | .src s => M s | v => (e : DelInEdge v) → Alp e.1
structure DelNetworkCode (n : ℕ) where
 M : Source → Type
 instFinM : ∀ s, Fintype (M s)
 instNeM : ∀ s, Nonempty (M s)
 Alp : DelEdge → Type
 instFinAlp : ∀ e, Fintype (Alp e)
 cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ (n * delEdgeCap e)
 enc : ∀ e : DelEdge, DelVertexInput M Alp (delEdgeSrc e) → Alp e
 dec : ∀ t : Sink, DelVertexInput M Alp (.sink t) → SinkDemand M t
def evalDelBn {n : ℕ} (d : DelNetworkCode n) (m : ∀ s, d.M s) : (E : Bottleneck) → d.Alp (.old (bnEdge E)) :=
 let rIn : DelVertexInput d.M d.Alp .rNode := (fun ⟨e', h'⟩ => match e', h' with | .sX_r, _ => d.enc .sX_r (m .X)); let send (e : Edge) := d.enc (.old e);
 fun
 | .A => send .bnA (fun ⟨e, h⟩ => match e, h with | .old .sC_pA, _ => send .sC_pA (m .C) | .old .sX_pA, _ => send .sX_pA rIn) | .B => send .bnB (fun ⟨e, h⟩ => match e, h with | .old .sC_pB, _ => send .sC_pB (m .C) | .old .sY_pB, _ => send .sY_pB (m .Y))
 | .U => send .bnU (fun ⟨e, h⟩ => match e, h with | .old .sC_pU, _ => send .sC_pU (m .C) | .old .sX_pU, _ => send .sX_pU rIn | .old .sY_pU, _ => send .sY_pU (m .Y)) | .V => send .bnV (fun ⟨e, h⟩ => match e, h with | .old .sX_pV, _ => send .sX_pV rIn | .old .sY_pV, _ => send .sY_pV (m .Y))
 | .W => send .bnW (fun ⟨e, h⟩ => match e, h with | .old .sC_pW, _ => send .sC_pW (m .C) | .old .sX_pW, _ => send .sX_pW rIn | .old .sY_pW, _ => send .sY_pW (m .Y) | .old .sK_pW, _ => send .sK_pW (m .K))
def evalDelEdge {n : ℕ} (d : DelNetworkCode n) (m : ∀ s, d.M s) : (e : DelEdge) → d.Alp e :=
 let rIn : DelVertexInput d.M d.Alp .rNode := (fun ⟨e', h'⟩ => match e', h' with | .sX_r, _ => d.enc .sX_r (m .X)); let send (e : Edge) := d.enc (.old e); let word := evalDelBn d m;
 fun
 | .sX_r => d.enc .sX_r (m .X) | .sX_g => d.enc .sX_g (m .X) | .sY_g => d.enc .sY_g (m .Y)
 | .old .sC_pA => send .sC_pA (m .C) | .old .sX_pA => send .sX_pA rIn | .old .sC_pB => send .sC_pB (m .C) | .old .sY_pB => send .sY_pB (m .Y)
 | .old .sC_pU => send .sC_pU (m .C) | .old .sX_pU => send .sX_pU rIn | .old .sY_pU => send .sY_pU (m .Y) | .old .sX_pV => send .sX_pV rIn | .old .sY_pV => send .sY_pV (m .Y)
 | .old .sC_pW => send .sC_pW (m .C) | .old .sX_pW => send .sX_pW rIn | .old .sY_pW => send .sY_pW (m .Y) | .old .sK_pW => send .sK_pW (m .K)
 | .old .bnA => word .A | .old .bnB => word .B | .old .bnU => word .U | .old .bnV => word .V | .old .bnW => word .W
 | .old .qA_T => send .qA_T (fun ⟨e, h⟩ => match e, h with | .old .bnA, _ => word .A) | .old .qB_T => send .qB_T (fun ⟨e, h⟩ => match e, h with | .old .bnB, _ => word .B)
 | .old .qW_TX => send .qW_TX (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W) | .old .qW_TY => send .qW_TY (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W)
 | .old .qW_TC => send .qW_TC (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W) | .old .qW_LA => send .qW_LA (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W)
 | .old .qA_LA => send .qA_LA (fun ⟨e, h⟩ => match e, h with | .old .bnA, _ => word .A) | .old .qU_LA => send .qU_LA (fun ⟨e, h⟩ => match e, h with | .old .bnU, _ => word .U)
 | .old .qW_LB => send .qW_LB (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W) | .old .qB_LB => send .qB_LB (fun ⟨e, h⟩ => match e, h with | .old .bnB, _ => word .B)
 | .old .qU_LB => send .qU_LB (fun ⟨e, h⟩ => match e, h with | .old .bnU, _ => word .U) | .old .qW_LC => send .qW_LC (fun ⟨e, h⟩ => match e, h with | .old .bnW, _ => word .W)
 | .old .qV_LC => send .qV_LC (fun ⟨e, h⟩ => match e, h with | .old .bnV, _ => word .V) | .old .sC_TX => send .sC_TX (m .C)
 | .old .sY_TX => send .sY_TX (m .Y) | .old .sK_TX => send .sK_TX (m .K) | .old .sC_TY => send .sC_TY (m .C)
 | .old .sX_TY => send .sX_TY rIn | .old .sK_TY => send .sK_TY (m .K) | .old .sX_TC => send .sX_TC rIn
 | .old .sY_TC => send .sY_TC (m .Y) | .old .sK_TC => send .sK_TC (m .K) | .old .sC_LC => send .sC_LC (m .C)
def evalDelSink {n : ℕ} (d : DelNetworkCode n) (t : Sink) (m : ∀ s, d.M s) : SinkDemand d.M t := d.dec t (fun e => evalDelEdge d m e.1)
def IsDelZeroError {n : ℕ} (d : DelNetworkCode n) : Prop := ∀ m : ∀ s, d.M s, ∀ t : Sink, evalDelSink d t m = trueDemand m t
noncomputable def delCodeRate (n : ℕ) (d : DelNetworkCode n) : Source → ℝ := fun s => Real.logb ((2:ℕ):ℝ) (@Fintype.card (d.M s) (d.instFinM s) : ℝ) / (n : ℝ)
def DelZeroErrorRegion : Set (Source → ℝ) := closure {r | (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, DelNetworkCode (n k)), (∀ k, IsDelZeroError (codes k)) ∧ ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ delCodeRate (n k) (codes k) s}
def delCodeError {n : ℕ} (d : DelNetworkCode n) (m : ∀ s, d.M s) : Prop := ∃ t : Sink, evalDelSink d t m ≠ trueDemand m t
noncomputable def delAvgError {n : ℕ} (d : DelNetworkCode n) : ℝ := letI : ∀ s, Fintype (d.M s) := d.instFinM;
 letI : DecidablePred (delCodeError d) := Classical.decPred _; ((Finset.univ.filter (delCodeError d)).card : ℝ) / (Fintype.card (∀ s, d.M s) : ℝ)
def DelVanishingErrorRegion : Set (Source → ℝ) := closure {r | (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, DelNetworkCode (n k)), Filter.Tendsto (fun k => delAvgError (codes k)) Filter.atTop (nhds 0) ∧
 ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ delCodeRate (n k) (codes k) s}
abbrev AugInEdge (v : AugVertex) : Type := {e : AugEdge // augEdgeDst e = v}
def AugVertexInput (M : Source → Type) (Alp : AugEdge → Type) : AugVertex → Type | .src s => M s | v => (e : AugInEdge v) → Alp e.1
structure AugNetworkCode (δ : ℝ) (n : ℕ) where
 M : Source → Type
 instFinM : ∀ s, Fintype (M s)
 instNeM : ∀ s, Nonempty (M s)
 Alp : AugEdge → Type
 instFinAlp : ∀ e, Fintype (Alp e)
 cap_del_ok : ∀ e : DelEdge, @Fintype.card (Alp (.ofDel e)) (instFinAlp (.ofDel e)) ≤ 2 ^ (n * delEdgeCap e)
 cap_helper_ok : (@Fintype.card (Alp .g_r) (instFinAlp .g_r) : ℝ) ≤ ((2:ℕ):ℝ) ^ (δ * (n : ℝ))
 enc : ∀ e : AugEdge, AugVertexInput M Alp (augEdgeSrc e) → Alp e
 dec : ∀ t : Sink, AugVertexInput M Alp (.sink t) → SinkDemand M t
def evalAugRIn {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) (m : ∀ s, d.M s) : AugVertexInput d.M d.Alp .rNode :=
 let gIn : AugVertexInput d.M d.Alp .gNode := fun ⟨e, h⟩ => match e, h with
  | .ofDel .sX_g, _ => d.enc (.ofDel .sX_g) (m .X) | .ofDel .sY_g, _ => d.enc (.ofDel .sY_g) (m .Y)
 fun ⟨e, h⟩ => match e, h with | .ofDel .sX_r, _ => d.enc (.ofDel .sX_r) (m .X) | .g_r, _ => d.enc .g_r gIn
def evalAugBn {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) (m : ∀ s, d.M s) : (E : Bottleneck) → d.Alp (.ofDel (.old (bnEdge E))) :=
 let rIn := evalAugRIn d m; let send (e : Edge) := d.enc (.ofDel (.old e));
 fun
 | .A => send .bnA (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .sC_pA), _ => send .sC_pA (m .C) | .ofDel (.old .sX_pA), _ => send .sX_pA rIn)
 | .B => send .bnB (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .sC_pB), _ => send .sC_pB (m .C) | .ofDel (.old .sY_pB), _ => send .sY_pB (m .Y))
 | .U => send .bnU (fun ⟨e, h⟩ => match e, h with
  | .ofDel (.old .sC_pU), _ => send .sC_pU (m .C) | .ofDel (.old .sX_pU), _ => send .sX_pU rIn | .ofDel (.old .sY_pU), _ => send .sY_pU (m .Y))
 | .V => send .bnV (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .sX_pV), _ => send .sX_pV rIn | .ofDel (.old .sY_pV), _ => send .sY_pV (m .Y))
 | .W => send .bnW (fun ⟨e, h⟩ => match e, h with
  | .ofDel (.old .sC_pW), _ => send .sC_pW (m .C) | .ofDel (.old .sX_pW), _ => send .sX_pW rIn
  | .ofDel (.old .sY_pW), _ => send .sY_pW (m .Y) | .ofDel (.old .sK_pW), _ => send .sK_pW (m .K))
def evalAugEdge {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) (m : ∀ s, d.M s) : (e : AugEdge) → d.Alp e :=
 let gIn : AugVertexInput d.M d.Alp .gNode := fun ⟨e, h⟩ => match e, h with
  | .ofDel .sX_g, _ => d.enc (.ofDel .sX_g) (m .X) | .ofDel .sY_g, _ => d.enc (.ofDel .sY_g) (m .Y)
 let rIn := evalAugRIn d m; let send (e : Edge) := d.enc (.ofDel (.old e)); let word := evalAugBn d m;
 fun
 | .g_r => d.enc .g_r gIn | .ofDel .sX_r => d.enc (.ofDel .sX_r) (m .X)
  | .ofDel .sX_g => d.enc (.ofDel .sX_g) (m .X) | .ofDel .sY_g => d.enc (.ofDel .sY_g) (m .Y)
  | .ofDel (.old .sC_pA) => send .sC_pA (m .C) | .ofDel (.old .sX_pA) => send .sX_pA rIn | .ofDel (.old .sC_pB) => send .sC_pB (m .C)
  | .ofDel (.old .sY_pB) => send .sY_pB (m .Y) | .ofDel (.old .sC_pU) => send .sC_pU (m .C) | .ofDel (.old .sX_pU) => send .sX_pU rIn
  | .ofDel (.old .sY_pU) => send .sY_pU (m .Y) | .ofDel (.old .sX_pV) => send .sX_pV rIn | .ofDel (.old .sY_pV) => send .sY_pV (m .Y)
  | .ofDel (.old .sC_pW) => send .sC_pW (m .C) | .ofDel (.old .sX_pW) => send .sX_pW rIn | .ofDel (.old .sY_pW) => send .sY_pW (m .Y)
  | .ofDel (.old .sK_pW) => send .sK_pW (m .K) | .ofDel (.old .bnA) => word .A | .ofDel (.old .bnB) => word .B
  | .ofDel (.old .bnU) => word .U | .ofDel (.old .bnV) => word .V | .ofDel (.old .bnW) => word .W
  | .ofDel (.old .qA_T) => send .qA_T (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnA), _ => word .A) | .ofDel (.old .qB_T) => send .qB_T (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnB), _ => word .B)
  | .ofDel (.old .qW_TX) => send .qW_TX (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W) | .ofDel (.old .qW_TY) => send .qW_TY (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W)
  | .ofDel (.old .qW_TC) => send .qW_TC (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W) | .ofDel (.old .qW_LA) => send .qW_LA (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W)
  | .ofDel (.old .qA_LA) => send .qA_LA (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnA), _ => word .A) | .ofDel (.old .qU_LA) => send .qU_LA (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnU), _ => word .U)
  | .ofDel (.old .qW_LB) => send .qW_LB (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W) | .ofDel (.old .qB_LB) => send .qB_LB (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnB), _ => word .B)
  | .ofDel (.old .qU_LB) => send .qU_LB (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnU), _ => word .U) | .ofDel (.old .qW_LC) => send .qW_LC (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnW), _ => word .W)
  | .ofDel (.old .qV_LC) => send .qV_LC (fun ⟨e, h⟩ => match e, h with | .ofDel (.old .bnV), _ => word .V) | .ofDel (.old .sC_TX) => send .sC_TX (m .C)
  | .ofDel (.old .sY_TX) => send .sY_TX (m .Y) | .ofDel (.old .sK_TX) => send .sK_TX (m .K) | .ofDel (.old .sC_TY) => send .sC_TY (m .C)
  | .ofDel (.old .sX_TY) => send .sX_TY rIn | .ofDel (.old .sK_TY) => send .sK_TY (m .K) | .ofDel (.old .sX_TC) => send .sX_TC rIn
  | .ofDel (.old .sY_TC) => send .sY_TC (m .Y) | .ofDel (.old .sK_TC) => send .sK_TC (m .K) | .ofDel (.old .sC_LC) => send .sC_LC (m .C)
def evalAugSink {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) (t : Sink) (m : ∀ s, d.M s) : SinkDemand d.M t := d.dec t (fun e => evalAugEdge d m e.1)
def IsAugZeroError {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) : Prop := ∀ m : ∀ s, d.M s, ∀ t : Sink, evalAugSink d t m = trueDemand m t
noncomputable def augCodeRate {δ : ℝ} (n : ℕ) (d : AugNetworkCode δ n) : Source → ℝ := fun s => Real.logb ((2:ℕ):ℝ) (@Fintype.card (d.M s) (d.instFinM s) : ℝ) / (n : ℝ)
def AugZeroErrorRegion (δ : ℝ) : Set (Source → ℝ) := closure {r | (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, AugNetworkCode δ (n k)), (∀ k, IsAugZeroError (codes k)) ∧ ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ augCodeRate (n k) (codes k) s}
def augCodeError {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) (m : ∀ s, d.M s) : Prop := ∃ t : Sink, evalAugSink d t m ≠ trueDemand m t
noncomputable def augAvgError {δ : ℝ} {n : ℕ} (d : AugNetworkCode δ n) : ℝ := letI : ∀ s, Fintype (d.M s) := d.instFinM;
 letI : DecidablePred (augCodeError d) := Classical.decPred _; ((Finset.univ.filter (augCodeError d)).card : ℝ) / (Fintype.card (∀ s, d.M s) : ℝ)
def AugVanishingErrorRegion (δ : ℝ) : Set (Source → ℝ) := closure {r | (∀ s : Source, 0 ≤ r s) ∧ ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
 ∃ (codes : ∀ k, AugNetworkCode δ (n k)), Filter.Tendsto (fun k => augAvgError (codes k)) Filter.atTop (nhds 0) ∧
 ∀ s : Source, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, r s - ε ≤ augCodeRate (n k) (codes k) s}
end DirectedCoding.Network.SpecDefs
namespace DirectedCoding
open Network.SpecDefs
noncomputable section
namespace Entropy
open Finset
variable {Ω A B C D : Type} [Fintype Ω]
open scoped Classical in
def cell (f : Ω → A) (x : Ω) := univ.filter fun y => f y = f x
def size (f : Ω → A) (x : Ω) : ℝ := (cell f x).card
def total (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω
def L (f : Ω → A) : ℝ := ∑ x, Real.log (size f x)
def bits (f : Ω → A) : ℝ := (Real.log (total Ω) - L f / total Ω) / Real.log ((2:ℕ):ℝ)
variable {n : ℕ} (d : NetworkCode n)
abbrev Input := ∀ i, d.M i
def word (e : Bottleneck) (x : Input d) := evalBn d x e
def H (e : Bottleneck) : ℝ := letI := d.instFinM; bits (word d e)
def sourceBits (i : Source) : ℝ := Real.logb ((2:ℕ):ℝ) (@Fintype.card (d.M i) (d.instFinM i) : ℝ)
end Entropy
end
/-- Theorem 1. -/
theorem separation : Nonempty (Vertex ≃ Fin 21) ∧ Nonempty (Edge ≃ Fin 41) ∧ (∀ u v k, DirPath u v k → k ≤ 3) ∧ (∃ u v, DirPath u v 3) ∧
 VanishingErrorRegion = BoxB ∧ ZeroErrorRegion = ZeroErrorPolytope ∧ bVec ∈ VanishingErrorRegion ∧ bVec ∉ ZeroErrorRegion ∧ ZeroErrorRegion ≠ VanishingErrorRegion ∧
 (∀ lam : ℝ, (lam • bVec) ∈ VanishingErrorRegion ↔ 0 ≤ lam ∧ lam ≤ 1) ∧ (∀ lam : ℝ, (lam • bVec) ∈ ZeroErrorRegion ↔ 0 ≤ lam ∧ lam ≤ ((167:ℕ):ℝ) / ((168:ℕ):ℝ)) ∧
 IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' VanishingErrorRegion) ((72:ℕ):ℝ) ∧
 IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' ZeroErrorRegion) (((215:ℕ):ℝ) / ((3:ℕ):ℝ)) := by sorry
/-- Lemma 2. -/
theorem counting_converse : (∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
 (@Fintype.card (d.M .C) (d.instFinM .C)) ^ 2 * (@Fintype.card (d.M .X) (d.instFinM .X)) ^ 2 *
 (@Fintype.card (d.M .Y) (d.instFinM .Y)) ^ 2 * (@Fintype.card (d.M .K) (d.instFinM .K)) ^ 3 ≤
 bnImageCard d .A * bnImageCard d .B * (bnImageCard d .U) ^ 2 * bnImageCard d .V * (bnImageCard d .W) ^ 3) ∧
 (∀ (n : ℕ) (d : NetworkCode n), 0 < n → IsZeroError d → F_lin (codeRate n d) ≤ ((167:ℕ):ℝ)) ∧ ZeroErrorRegion ⊆ ZeroErrorPolytope := by sorry
/-- Lemma 3. -/
theorem syndrome_existence : ∀ n : ℕ, 0 < n → ∃ H : SyndromeMatrix n, syndromeFailFrac H ≤ ((2:ℕ):ℝ) ^ (-(n : ℝ) / ((27:ℕ):ℝ)) := by sorry
/-- Section 4. -/
theorem corner_codes : (∀ n : ℕ, 0 < n → ∃ d : NetworkCode n, (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s)) ∧
 (∀ m : ∀ s, d.M s, ∀ t : Sink, t ≠ .T → evalSink d t m = trueDemand m t) ∧
 avgError d ≤ ((2:ℕ):ℝ) ^ (-(n : ℝ) / ((27:ℕ):ℝ))) ∧ BoxB ⊆ {r | IsSupportedVanishingError r} ∧ VanishingErrorRegion = BoxB := by sorry
/-- Section 5. -/
theorem face_codes :
 let row (n a b c k : ℕ) : Prop := (∃ d : NetworkCode n, IsZeroError d ∧
  @Fintype.card (d.M .C) (d.instFinM .C) = 2 ^ a ∧ @Fintype.card (d.M .X) (d.instFinM .X) = 2 ^ b ∧
  @Fintype.card (d.M .Y) (d.instFinM .Y) = 2 ^ c ∧ @Fintype.card (d.M .K) (d.instFinM .K) = 2 ^ k);
 row 2 47 24 24 48 ∧ row 2 48 23 24 48 ∧ row 2 48 24 23 48 ∧ row 3 72 36 36 71 ∧
 ZeroErrorPolytope ⊆ {r | IsSupportedZeroError r} ∧ ZeroErrorRegion = ZeroErrorPolytope := by sorry
/-- Corollary 4. -/
theorem edge_removal : Nonempty (AugVertex ≃ Fin 23) ∧ Nonempty (AugEdge ≃ Fin 45) ∧ Nonempty (DelEdge ≃ Fin 44) ∧
 (∀ e : AugEdge, augVertexLayer (augEdgeSrc e) < augVertexLayer (augEdgeDst e)) ∧
 (∀ u v k, AugDirPath u v k → k ≤ 5) ∧ (∃ u v, AugDirPath u v 5) ∧ (∀ u v k, DelDirPath u v k → k ≤ 4) ∧ (∃ u v, DelDirPath u v 4) ∧
 DelZeroErrorRegion = ZeroErrorPolytope ∧ AugZeroErrorRegion 0 = ZeroErrorPolytope ∧ bVec ∉ DelZeroErrorRegion ∧
 IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' DelZeroErrorRegion) (((215:ℕ):ℝ) / ((3:ℕ):ℝ)) ∧
 (∀ δ : ℝ, 0 < δ → IsGreatest ((fun r : Source → ℝ => ∑ s : Source, r s) '' AugZeroErrorRegion δ) ((72:ℕ):ℝ)) ∧
 (∀ (δ : ℝ) (n : ℕ), 0 < n → ((9:ℕ):ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) → ∃ d : AugNetworkCode δ (n + 1),
 IsAugZeroError d ∧ @Fintype.card (d.Alp .g_r) (d.instFinAlp .g_r) = 512 ∧ (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s))) ∧
 (∀ (δ : ℝ) (n : ℕ), 0 < n → ((5:ℕ):ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) → ∃ d : AugNetworkCode δ (n + 1),
 IsAugZeroError d ∧ @Fintype.card (d.Alp .g_r) (d.instFinAlp .g_r) = 32 ∧ (∀ s : Source, @Fintype.card (d.M s) (d.instFinM s) = 2 ^ (n * srcCap s))) ∧
 (∀ δ : ℝ, 0 < δ → bVec ∈ AugZeroErrorRegion δ) ∧ DelVanishingErrorRegion = BoxB ∧ AugVanishingErrorRegion 0 = BoxB ∧
 (∀ δ : ℝ, 0 ≤ δ → BoxB ⊆ AugVanishingErrorRegion δ) ∧
 (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ, (∀ s : Source, 0 ≤ r s) ∧ r .C ≤ ((24:ℕ):ℝ) ∧ r .X ≤ ((12:ℕ):ℝ) ∧ r .Y ≤ ((12:ℕ):ℝ) + δ ∧ r .K ≤ ((24:ℕ):ℝ) ∧ r .X + r .Y ≤ ((24:ℕ):ℝ)) ∧
 (∀ δ : ℝ, 0 ≤ δ → ∀ r ∈ AugVanishingErrorRegion δ, ∃ r' ∈ DelVanishingErrorRegion, ∀ s : Source, |r s - r' s| ≤ δ) ∧
 (∀ r ∈ DelZeroErrorRegion, ∃ s : Source, (1 / ((9:ℕ):ℝ) : ℝ) ≤ |bVec s - r s|) ∧ (∃ r ∈ DelZeroErrorRegion, ∀ s : Source, |bVec s - r s| = 1 / ((9:ℕ):ℝ)) := by sorry
/-- Section 6. -/
theorem matrix_covers : ∀ n : ℕ, (0 < n → ∀ H : SyndromeMatrix n, syndromeFailFrac H ≤ ((2:ℕ):ℝ) ^ (-(n : ℝ) / ((27:ℕ):ℝ)) →
  ∃ T : Fin 512 → Fin (4 * n) → GF8, ∀ z : Fin (4 * n) → GF8, ∃ j : Fin 512, syndromeGoodOn H (zeroSet (z + T j))) ∧
 (∃ F : GF8 × Fin 3 → SyndromeMatrix n, ∀ z : Fin (4 * n) → GF8, ∃ j : GF8 × Fin 3, syndromeGoodOn (F j) (zeroSet (z + (fun _ : Fin (4 * n) => j.1)))) := by sorry
/-- Appendix A. -/
theorem entropy_converse : ∀ (n : ℕ) (d : NetworkCode n), IsZeroError d →
 ((2:ℕ):ℝ) * (Entropy.sourceBits d .C + Entropy.sourceBits d .X + Entropy.sourceBits d .Y) + ((3:ℕ):ℝ) * Entropy.sourceBits d .K ≤
 Entropy.H d .A + Entropy.H d .B + ((2:ℕ):ℝ) * Entropy.H d .U + Entropy.H d .V + ((3:ℕ):ℝ) * Entropy.H d .W := by sorry
end DirectedCoding
