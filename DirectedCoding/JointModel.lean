module
public import DirectedCoding.Network.SpecDefs

@[expose] public section
namespace DirectedCoding
open DirectedCoding.Network.SpecDefs

/-! Independent factors at all four sites of the subdivided network. -/
structure JointCode (n : ℕ) where
  Msg : EqualRateIdx → Type
  instFinMsg : ∀ i, Fintype (Msg i)
  instNeMsg : ∀ i, Nonempty (Msg i)
  Alp : UnitEdge → Type
  instFinAlp : ∀ e, Fintype (Alp e)
  cap_ok : ∀ e, @Fintype.card (Alp e) (instFinAlp e) ≤ 2 ^ n
  enc : ∀ e : UnitEdge,
    UnitVertexInput (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) Alp (unitEdgeSrc e) → Alp e
  dec : ∀ t : Sink,
    UnitVertexInput (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) Alp (.orig (.sink t)) →
    SinkDemand (fun s => (j : Fin (srcCap s)) → Msg ⟨s, j⟩) t

def JointCode.toUnitNetworkCode {n : ℕ} (ec : JointCode n) : UnitNetworkCode n where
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

def JointZeroSupported (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, JointCode (n k)),
      (∀ k, IsUnitZeroError (codes k).toUnitNetworkCode) ∧
      ∀ i : EqualRateIdx, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀,
        R - ε ≤ Real.logb 2 (@Fintype.card ((codes k).Msg i) ((codes k).instFinMsg i) : ℝ) / (n k : ℝ)

def JointVanSupported (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (n : ℕ → ℕ), StrictMono n ∧ (∀ k, 0 < n k) ∧
    ∃ (codes : ∀ k, JointCode (n k)),
      Filter.Tendsto (fun k => unitAvgError (codes k).toUnitNetworkCode) Filter.atTop (nhds 0) ∧
      ∀ i : EqualRateIdx, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀,
        R - ε ≤ Real.logb 2 (@Fintype.card ((codes k).Msg i) ((codes k).instFinMsg i) : ℝ) / (n k : ℝ)

def JointZeroRegion : Set ℝ := closure {R | JointZeroSupported R}

def JointVanRegion : Set ℝ := closure {R | JointVanSupported R}

def jointStmt : Prop :=
  JointZeroRegion = EqualRateZeroRegion ∧ JointVanRegion = EqualRateVanRegion ∧
  IsGreatest JointVanRegion 1 ∧ IsGreatest JointZeroRegion (167 / 168)

end DirectedCoding
