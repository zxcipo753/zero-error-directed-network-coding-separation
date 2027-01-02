module

public import DirectedCoding.Network.GraphModel
public import DirectedCoding.Network.ZeroErrorConverse
public import DirectedCoding.Network.VanishingCode
public import DirectedCoding.Network.BinaryCodes

@[expose] public section

namespace DirectedCoding.Network.EqualRateUnitEdge

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel
open DirectedCoding.Network.ZeroErrorConverse
open DirectedCoding.Network.VanishingCode
open DirectedCoding.Network.BinaryCodes

/-!
# Section 5 (Continued): 72 Equal-Rate Messages and Unit-Capacity Two-Hop DAG

Proves:
1. `Fintype.card EqualRateIdx = 72`.
2. `IsGreatest EqualRateVanRegion 1` and `IsGreatest EqualRateZeroRegion (167 / 168)`.
3. `Fintype.card UnitVertex = 825` and `Fintype.card UnitEdge = 1608`.
4. `UnitVanishingErrorRegion = VanishingErrorRegion` and `UnitZeroErrorRegion = ZeroErrorRegion`.
-/

/-! ## Part 1: Equal-Rate (72-Message) Formulation -/

lemma card_equalRateIdx : Fintype.card EqualRateIdx = 72 := by
  rw [Fintype.card_sigma, sum_source]
  simp only [srcCap]
  decide

lemma equalRate_to_codeRate_lb {n : ℕ} (hn : 0 < n) (ec : EqualRateCode n) (s : Source) (L : ℝ)
    (hL : ∀ j : Fin (srcCap s),
      L ≤ Real.logb 2 (@Fintype.card (ec.Msg ⟨s, j⟩) (ec.instFinMsg ⟨s, j⟩) : ℝ) / (n : ℝ)) :
    (srcCap s : ℝ) * L ≤ codeRate n ec.toNetworkCode s := by
  let _ : ∀ j : Fin (srcCap s), Fintype (ec.Msg ⟨s, j⟩) := fun j => ec.instFinMsg ⟨s, j⟩
  let _ : ∀ j : Fin (srcCap s), Nonempty (ec.Msg ⟨s, j⟩) := fun j => ec.instNeMsg ⟨s, j⟩
  have _ := hn
  unfold codeRate
  rw [Nat.cast_ofNat]
  have hcard : (@Fintype.card (ec.toNetworkCode.M s) (ec.toNetworkCode.instFinM s) : ℝ) =
      ∏ j : Fin (srcCap s), (Fintype.card (ec.Msg ⟨s, j⟩) : ℝ) := by
    change (Fintype.card ((j : Fin (srcCap s)) → ec.Msg ⟨s, j⟩) : ℝ) = _
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [hcard, Real.logb_prod Finset.univ _ (fun j _ => by
    exact_mod_cast (Fintype.card_pos (α := ec.Msg ⟨s, j⟩)).ne')]
  rw [Finset.sum_div]
  calc (srcCap s : ℝ) * L
      = ∑ _j : Fin (srcCap s), L := by simp
    _ ≤ ∑ j : Fin (srcCap s), Real.logb 2 (Fintype.card (ec.Msg ⟨s, j⟩) : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum (fun j _ => hL j)

lemma equalRateZeroSupported_ray {R : ℝ} (hR : EqualRateZeroSupported R) :
    IsSupportedZeroError (R • bVec) := by
  rcases hR with ⟨hRnn, n, hmono, hpos, codes, hze, hrate⟩
  refine ⟨fun s => mul_nonneg hRnn (by cases s <;> dsimp [bVec, srcCap] <;> norm_num),
    n, hmono, hpos, fun k => (codes k).toNetworkCode, hze, ?_⟩
  intro s ε hε
  have hcap_pos : (0 : ℝ) < (srcCap s : ℝ) := by cases s <;> dsimp [srcCap] <;> norm_num
  have hε' : 0 < ε / (srcCap s : ℝ) := div_pos hε hcap_pos
  have hK : ∀ j : Fin (srcCap s), ∃ K₀, ∀ k ≥ K₀,
      R - ε / (srcCap s : ℝ) ≤
        Real.logb 2 (@Fintype.card ((codes k).Msg ⟨s, j⟩) ((codes k).instFinMsg ⟨s, j⟩) : ℝ) / (n k : ℝ) :=
    fun j => hrate ⟨s, j⟩ (ε / (srcCap s : ℝ)) hε'
  classical
  let K₀ : ℕ := Finset.univ.sup (fun j : Fin (srcCap s) => (hK j).choose)
  refine ⟨K₀, fun k hk => ?_⟩
  have hlb := equalRate_to_codeRate_lb (hpos k) (codes k) s (R - ε / (srcCap s : ℝ)) (fun j => by
    have hj : (hK j).choose ≤ K₀ := Finset.le_sup (f := fun j => (hK j).choose) (Finset.mem_univ j)
    exact (hK j).choose_spec k (le_trans hj hk))
  have hEq : (srcCap s : ℝ) * (R - ε / (srcCap s : ℝ)) = (R • bVec) s - ε := by
    simp only [Pi.smul_apply, smul_eq_mul, bVec]
    field_simp [ne_of_gt hcap_pos]
  linarith

lemma equalRateVanSupported_ray {R : ℝ} (hR : EqualRateVanSupported R) :
    IsSupportedVanishingError (R • bVec) := by
  rcases hR with ⟨hRnn, n, hmono, hpos, codes, herr, hrate⟩
  refine ⟨fun s => mul_nonneg hRnn (by cases s <;> dsimp [bVec, srcCap] <;> norm_num),
    n, hmono, hpos, fun k => (codes k).toNetworkCode, herr, ?_⟩
  intro s ε hε
  have hcap_pos : (0 : ℝ) < (srcCap s : ℝ) := by cases s <;> dsimp [srcCap] <;> norm_num
  have hε' : 0 < ε / (srcCap s : ℝ) := div_pos hε hcap_pos
  have hK : ∀ j : Fin (srcCap s), ∃ K₀, ∀ k ≥ K₀,
      R - ε / (srcCap s : ℝ) ≤
        Real.logb 2 (@Fintype.card ((codes k).Msg ⟨s, j⟩) ((codes k).instFinMsg ⟨s, j⟩) : ℝ) / (n k : ℝ) :=
    fun j => hrate ⟨s, j⟩ (ε / (srcCap s : ℝ)) hε'
  classical
  let K₀ : ℕ := Finset.univ.sup (fun j : Fin (srcCap s) => (hK j).choose)
  refine ⟨K₀, fun k hk => ?_⟩
  have hlb := equalRate_to_codeRate_lb (hpos k) (codes k) s (R - ε / (srcCap s : ℝ)) (fun j => by
    have hj : (hK j).choose ≤ K₀ := Finset.le_sup (f := fun j => (hK j).choose) (Finset.mem_univ j)
    exact (hK j).choose_spec k (le_trans hj hk))
  have hEq : (srcCap s : ℝ) * (R - ε / (srcCap s : ℝ)) = (R • bVec) s - ε := by
    simp only [Pi.smul_apply, smul_eq_mul, bVec]
    field_simp [ne_of_gt hcap_pos]
  linarith

lemma equalRateZeroRegion_upper : ∀ R ∈ EqualRateZeroRegion, R ≤ 167 / 168 := by
  intro R hR
  have hcont : Continuous (fun t : ℝ => t • bVec) := continuous_id.smul continuous_const
  have hmem : (R • bVec) ∈ ZeroErrorRegion := by
    have himg : (R • bVec) ∈ (fun t : ℝ => t • bVec) '' EqualRateZeroRegion := ⟨R, hR, rfl⟩
    have hsub1 : (fun t : ℝ => t • bVec) '' EqualRateZeroRegion ⊆
        closure ((fun t : ℝ => t • bVec) '' {t | EqualRateZeroSupported t}) :=
      image_closure_subset_closure_image hcont
    have hsub2 : (fun t : ℝ => t • bVec) '' {t | EqualRateZeroSupported t} ⊆
        {r | IsSupportedZeroError r} := by
      rintro _ ⟨t, ht, rfl⟩; exact equalRateZeroSupported_ray ht
    exact closure_mono hsub2 (hsub1 himg)
  rw [zeroErrorRegion_eq_polytope] at hmem
  have hF : F_lin (R • bVec) ≤ 167 := by simpa only [Set.mem_ofPred_eq, Nat.cast_ofNat] using hmem.2
  have hF_eq : F_lin (R • bVec) = 168 * R := by
    unfold F_lin bVec
    rw [sum_source]
    simp [fWeight, srcCap]
    ring
  linarith

lemma equalRateVanRegion_upper : ∀ R ∈ EqualRateVanRegion, R ≤ 1 := by
  intro R hR
  have hcont : Continuous (fun t : ℝ => t • bVec) := continuous_id.smul continuous_const
  have hmem : (R • bVec) ∈ VanishingErrorRegion := by
    have himg : (R • bVec) ∈ (fun t : ℝ => t • bVec) '' EqualRateVanRegion := ⟨R, hR, rfl⟩
    have hsub1 : (fun t : ℝ => t • bVec) '' EqualRateVanRegion ⊆
        closure ((fun t : ℝ => t • bVec) '' {t | EqualRateVanSupported t}) :=
      image_closure_subset_closure_image hcont
    have hsub2 : (fun t : ℝ => t • bVec) '' {t | EqualRateVanSupported t} ⊆
        {r | IsSupportedVanishingError r} := by
      rintro _ ⟨t, ht, rfl⟩; exact equalRateVanSupported_ray ht
    exact closure_mono hsub2 (hsub1 himg)
  rw [vanishingErrorRegion_eq_boxB] at hmem
  have hC := (hmem .C).2
  simp only [Pi.smul_apply, smul_eq_mul, bVec, srcCap] at hC
  norm_num at hC
  linarith

/-! ### Transporting a `NetworkCode` to an `EqualRateCode` along Source Bijections -/

def mapVertexInputEquiv {M₁ M₂ : Source → Type} {Alp : Edge → Type}
    (eqv : ∀ s : Source, M₁ s ≃ M₂ s) :
    ∀ v : Vertex, VertexInput M₁ Alp v → VertexInput M₂ Alp v
  | .src s, m => eqv s m
  | .pNode _, f => f
  | .qNode _, f => f
  | .sink _, f => f

def mapSinkDemandInv {M₁ M₂ : Source → Type} (eqv : ∀ s : Source, M₁ s ≃ M₂ s) :
    ∀ t : Sink, SinkDemand M₂ t → SinkDemand M₁ t
  | .T, (c, x, y) => ((eqv .C).symm c, (eqv .X).symm x, (eqv .Y).symm y)
  | .T_X, x => (eqv .X).symm x
  | .T_Y, y => (eqv .Y).symm y
  | .T_C, c => (eqv .C).symm c
  | .L_A, k => (eqv .K).symm k
  | .L_B, k => (eqv .K).symm k
  | .L_C, k => (eqv .K).symm k

def transportToEqualRate {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s) :
    EqualRateCode n where
  Msg := Msg
  instFinMsg := instFin
  instNeMsg := instNe
  Alp := code.Alp
  instFinAlp := code.instFinAlp
  cap_ok := code.cap_ok
  enc := fun e inp => code.enc e (mapVertexInputEquiv eqv (edgeSrc e) inp)
  dec := fun t inp => mapSinkDemandInv eqv t (code.dec t inp)

lemma evalEdge_transport {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s)
    (msg : ∀ s, (j : Fin (srcCap s)) → Msg ⟨s, j⟩) (e : Edge) :
    evalEdge (transportToEqualRate code Msg instFin instNe eqv).toNetworkCode msg e =
      evalEdge code (fun s => eqv s (msg s)) e := by
  cases e <;> rfl

lemma evalSink_transport {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s)
    (t : Sink) (msg : ∀ s, (j : Fin (srcCap s)) → Msg ⟨s, j⟩) :
    evalSink (transportToEqualRate code Msg instFin instNe eqv).toNetworkCode t msg =
      mapSinkDemandInv eqv t (evalSink code t (fun s => eqv s (msg s))) := by
  dsimp only [evalSink, transportToEqualRate, EqualRateCode.toNetworkCode]
  rfl

lemma codeError_transport_iff {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s)
    (msg : ∀ s, (j : Fin (srcCap s)) → Msg ⟨s, j⟩) :
    codeError (transportToEqualRate code Msg instFin instNe eqv).toNetworkCode msg ↔
      codeError code (fun s => eqv s (msg s)) := by
  unfold codeError
  apply exists_congr
  intro t
  rw [evalSink_transport]
  have htrue : trueDemand msg t = mapSinkDemandInv eqv t (trueDemand (fun s => eqv s (msg s)) t) := by
    cases t <;> simp [trueDemand, mapSinkDemandInv] <;> rfl
  change mapSinkDemandInv eqv t (evalSink code t (fun s => eqv s (msg s))) ≠ trueDemand msg t ↔ _
  rw [htrue]
  have hinj : Function.Injective (mapSinkDemandInv eqv t) := by
    cases t
    · rintro ⟨c₁, x₁, y₁⟩ ⟨c₂, x₂, y₂⟩ h
      dsimp only [mapSinkDemandInv] at h
      rcases Prod.mk.inj h with ⟨hc, hxy⟩
      rcases Prod.mk.inj hxy with ⟨hx, hy⟩
      exact Prod.ext ((eqv .C).symm.injective hc)
        (Prod.ext ((eqv .X).symm.injective hx) ((eqv .Y).symm.injective hy))
    all_goals intro a b h; exact (eqv _).symm.injective h
  exact hinj.ne_iff

lemma avgError_transport {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s) :
    avgError (transportToEqualRate code Msg instFin instNe eqv).toNetworkCode = avgError code := by
  classical
  let ec := transportToEqualRate code Msg instFin instNe eqv
  let _ : ∀ s, Fintype (ec.toNetworkCode.M s) := ec.toNetworkCode.instFinM
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  let bigEqv : (∀ s, ec.toNetworkCode.M s) ≃ (∀ s, code.M s) := Equiv.piCongrRight eqv
  have htot : Fintype.card (∀ s, ec.toNetworkCode.M s) = Fintype.card (∀ s, code.M s) :=
    Fintype.card_congr bigEqv
  have herr : (Finset.univ.filter (codeError ec.toNetworkCode)).card =
      (Finset.univ.filter (codeError code)).card := by
    refine Finset.card_bij (fun msg _ => bigEqv msg) ?_ ?_ ?_
    · intro msg hmsg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
      exact (codeError_transport_iff code Msg instFin instNe eqv msg).mp hmsg
    · intro m₁ _ m₂ _ h; exact bigEqv.injective h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨bigEqv.symm m, ?_, bigEqv.apply_symm_apply m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine (codeError_transport_iff code Msg instFin instNe eqv (bigEqv.symm m)).mpr ?_
      have : (fun s => eqv s (bigEqv.symm m s)) = m := by
        funext s; exact (eqv s).apply_symm_apply (m s)
      rwa [this]
  unfold avgError
  congr 1
  · exact_mod_cast herr
  · exact_mod_cast htot

lemma isZeroError_transport {n : ℕ} (code : NetworkCode n)
    (Msg : EqualRateIdx → Type) (instFin : ∀ i, Fintype (Msg i)) (instNe : ∀ i, Nonempty (Msg i))
    (eqv : ∀ s : Source, ((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ code.M s)
    (hze : IsZeroError code) :
    IsZeroError (transportToEqualRate code Msg instFin instNe eqv).toNetworkCode := by
  intro msg herr
  exact hze (fun s => eqv s (msg s)) ((codeError_transport_iff code Msg instFin instNe eqv msg).mp herr)

lemma equalRateVan_one_mem : (1 : ℝ) ∈ EqualRateVanRegion := by
  apply subset_closure
  refine ⟨by norm_num, fun k => k + 1, fun _ _ hab => Nat.add_lt_add_right hab 1,
    fun k => Nat.succ_pos k, ?_⟩
  have hex : ∀ k : ℕ, ∃ ec : EqualRateCode (k + 1),
      avgError ec.toNetworkCode ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 27) ∧
      ∀ i : EqualRateIdx, @Fintype.card (ec.Msg i) (ec.instFinMsg i) = 2 ^ (k + 1) := by
    intro k
    obtain ⟨base, hbase_card, _, hbase_err⟩ := corner_vanishing_code_exists (k + 1) (by omega)
    let Msg : EqualRateIdx → Type := fun _ => Fin (2 ^ (k + 1))
    have heqv : ∀ s : Source, Nonempty (((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ base.M s) := by
      intro s
      let _ := base.instFinM s
      apply Fintype.card_eq.mp
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, hbase_card s]
    let ec := transportToEqualRate base Msg (fun _ => inferInstance)
      (fun _ => ⟨⟨0, by positivity⟩⟩) (fun s => Classical.choice (heqv s))
    refine ⟨ec, ?_, fun i => by simp [ec, transportToEqualRate, Msg]⟩
    rw [avgError_transport]
    exact hbase_err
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
    exact squeeze_zero (fun k => avgError_nonneg _) (fun k => (hex k).choose_spec.1) hupper
  · intro i ε hε
    refine ⟨0, fun k _ => ?_⟩
    rw [(hex k).choose_spec.2 i]
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      div_self (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]
    linarith

lemma equalRateZero_167_168_mem : (167 / 168 : ℝ) ∈ EqualRateZeroRegion := by
  apply subset_closure
  let nSeq : ℕ → ℕ := fun k =>
    (24 * (k + 1)) * 2 + (12 * (k + 1)) * 2 + (12 * (k + 1)) * 2 + (24 * (k + 1)) * 3
  have hnSeq : ∀ k, nSeq k = (k + 1) * 168 := fun k => by dsimp only [nSeq]; ring
  refine ⟨by norm_num, nSeq,
    fun a b hab => by rw [hnSeq a, hnSeq b]; omega,
    fun k => by rw [hnSeq k]; omega, ?_⟩
  have hex : ∀ k : ℕ, ∃ ec : EqualRateCode (nSeq k),
      IsZeroError ec.toNetworkCode ∧
      ∀ i : EqualRateIdx, @Fintype.card (ec.Msg i) (ec.instFinMsg i) = 2 ^ ((k + 1) * 167) := by
    intro k
    let base : NetworkCode (nSeq k) :=
      multiBoundaryCode (24 * (k + 1)) (12 * (k + 1)) (12 * (k + 1)) (24 * (k + 1))
    have hze : IsZeroError base :=
      multiBoundaryCode_isZeroError (24 * (k + 1)) (12 * (k + 1)) (12 * (k + 1)) (24 * (k + 1))
    have hbase_card : ∀ s : Source,
        @Fintype.card (base.M s) (base.instFinM s) = 2 ^ ((k + 1) * 167 * srcCap s) := by
      intro s
      cases s
      · rw [multiBoundaryCode_card_C]; congr 1; dsimp only [srcCap]; omega
      · rw [multiBoundaryCode_card_X]; congr 1; dsimp only [srcCap]; omega
      · rw [multiBoundaryCode_card_Y]; congr 1; dsimp only [srcCap]; omega
      · rw [multiBoundaryCode_card_K]; congr 1; dsimp only [srcCap]; omega
    let Msg : EqualRateIdx → Type := fun _ => Fin (2 ^ ((k + 1) * 167))
    have heqv : ∀ s : Source, Nonempty (((j : Fin (srcCap s)) → Msg ⟨s, j⟩) ≃ base.M s) := by
      intro s
      let _ := base.instFinM s
      apply Fintype.card_eq.mp
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, hbase_card s]
    let ec := transportToEqualRate base Msg (fun _ => inferInstance)
      (fun _ => ⟨⟨0, by positivity⟩⟩) (fun s => Classical.choice (heqv s))
    refine ⟨ec, isZeroError_transport base _ _ _ _ hze, fun i => by simp [ec, transportToEqualRate, Msg]⟩
  refine ⟨fun k => (hex k).choose, fun k => (hex k).choose_spec.1, ?_⟩
  intro i ε hε
  refine ⟨0, fun k _ => ?_⟩
  rw [(hex k).choose_spec.2 i, hnSeq k]
  have hcast : ((2 ^ ((k + 1) * 167) : ℕ) : ℝ) = (2 : ℝ) ^ ((k + 1) * 167) := by push_cast; rfl
  rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hdiv : (((k + 1) * 167 : ℕ) : ℝ) / (((k + 1) * 168 : ℕ) : ℝ) = 167 / 168 := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  rw [hdiv]
  linarith

theorem isGreatest_equalRateVan : IsGreatest EqualRateVanRegion 1 :=
  ⟨equalRateVan_one_mem, equalRateVanRegion_upper⟩

theorem isGreatest_equalRateZero : IsGreatest EqualRateZeroRegion (167 / 168) :=
  ⟨equalRateZero_167_168_mem, equalRateZeroRegion_upper⟩

/-! ## Part 2: Unit-Edge Two-Hop Replacement DAG ($G_{\mathrm{unit}}$) -/

lemma card_edgeLane : Fintype.card EdgeLane = 804 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_edgeCap

lemma card_unitVertex : Fintype.card UnitVertex = 825 := by
  rw [Fintype.card_congr UnitVertex.equivSum, Fintype.card_sum, card_vertex, card_edgeLane]

lemma card_unitEdge : Fintype.card UnitEdge = 1608 := by
  rw [Fintype.card_congr UnitEdge.equivSum, Fintype.card_sum, card_edgeLane]

/-! ### Forward Simulation: `NetworkCode n → UnitNetworkCode n` -/

noncomputable def packEdgeWord {n : ℕ} (code : NetworkCode n) (e : Edge) :
    code.Alp e → (Fin (edgeCap e) → Fin (2 ^ n)) := by
  letI := code.instFinAlp e
  have hle : Fintype.card (code.Alp e) ≤ Fintype.card (Fin (edgeCap e) → Fin (2 ^ n)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    exact code.cap_ok e
  exact ⇑(Function.Embedding.nonempty_of_card_le hle).some

lemma packEdgeWord_injective {n : ℕ} (code : NetworkCode n) (e : Edge) :
    Function.Injective (packEdgeWord code e) := by
  unfold packEdgeWord
  let _ := code.instFinAlp e
  have hle : Fintype.card (code.Alp e) ≤ Fintype.card (Fin (edgeCap e) → Fin (2 ^ n)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    exact code.cap_ok e
  exact (Function.Embedding.nonempty_of_card_le hle).some.injective

lemma nonempty_code_alp {n : ℕ} (code : NetworkCode n) (e : Edge) : Nonempty (code.Alp e) :=
  ⟨evalEdge code (fun s => Classical.choice (code.instNeM s)) e⟩

noncomputable def unpackEdgeWord {n : ℕ} (code : NetworkCode n) (e : Edge) :
    (Fin (edgeCap e) → Fin (2 ^ n)) → code.Alp e :=
  letI := nonempty_code_alp code e
  Function.invFun (packEdgeWord code e)

lemma unpack_pack {n : ℕ} (code : NetworkCode n) (e : Edge) (a : code.Alp e) :
    unpackEdgeWord code e (packEdgeWord code e a) = a := by
  let _ := nonempty_code_alp code e
  exact Function.leftInverse_invFun (packEdgeWord_injective code e) a

noncomputable def unpackVertexInput {n : ℕ} (code : NetworkCode n) :
    ∀ v : Vertex, UnitVertexInput code.M (fun _ => Fin (2 ^ n)) (.orig v) →
      VertexInput code.M code.Alp v
  | .src _, m => m
  | .pNode _, inp => fun ⟨e, he⟩ =>
      unpackEdgeWord code e (fun i => inp ⟨.leg2 ⟨e, i⟩, by simp [unitEdgeDst, he]⟩)
  | .qNode _, inp => fun ⟨e, he⟩ =>
      unpackEdgeWord code e (fun i => inp ⟨.leg2 ⟨e, i⟩, by simp [unitEdgeDst, he]⟩)
  | .sink _, inp => fun ⟨e, he⟩ =>
      unpackEdgeWord code e (fun i => inp ⟨.leg2 ⟨e, i⟩, by simp [unitEdgeDst, he]⟩)

noncomputable def toUnitCode {n : ℕ} (code : NetworkCode n) : UnitNetworkCode n where
  M := code.M
  instFinM := code.instFinM
  instNeM := code.instNeM
  Alp := fun _ => Fin (2 ^ n)
  instFinAlp := fun _ => inferInstance
  cap_ok := fun _ => by simp
  enc := fun ue inp =>
    match ue with
    | .leg1 ⟨e, i⟩ => packEdgeWord code e (code.enc e (unpackVertexInput code (edgeSrc e) inp)) i
    | .leg2 l => inp ⟨.leg1 l, rfl⟩
  dec := fun t inp => code.dec t (unpackVertexInput code (.sink t) inp)

private lemma evalUnitLane_toUnitCode_bn {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s)
    (E : Bottleneck) (j : Fin (edgeCap (bnEdge E))) :
    evalUnitLane (toUnitCode code) msg (bnEdge E) j =
      packEdgeWord code (bnEdge E) (evalBn code msg E) j := by
  cases E <;>
  · dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalBn, bnEdge, edgeSrc, edgeDst]
    congr 2
    funext ⟨e', he'⟩
    cases e' <;> cases he' <;>
    · trans unpackEdgeWord code _ (packEdgeWord code _ (code.enc _ (msg _)))
      · congr 1
      · exact unpack_pack code _ _

lemma evalUnitLane_toUnitCode {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s) (e : Edge)
    (i : Fin (edgeCap e)) :
    evalUnitLane (toUnitCode code) msg e i = packEdgeWord code e (evalEdge code msg e) i := by
  cases e
  case bnA => exact evalUnitLane_toUnitCode_bn code msg .A i
  case bnB => exact evalUnitLane_toUnitCode_bn code msg .B i
  case bnU => exact evalUnitLane_toUnitCode_bn code msg .U i
  case bnV => exact evalUnitLane_toUnitCode_bn code msg .V i
  case bnW => exact evalUnitLane_toUnitCode_bn code msg .W i
  case qA_T | qA_LA =>
    dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalEdge, edgeSrc, edgeDst]
    congr 2; funext ⟨e', he'⟩; cases e' <;> cases he'
    have h : (fun j => evalUnitLane (toUnitCode code) msg .bnA j) =
        packEdgeWord code .bnA (evalBn code msg .A) :=
      funext (fun j => evalUnitLane_toUnitCode_bn code msg .A j)
    change unpackEdgeWord code .bnA (fun j => evalUnitLane (toUnitCode code) msg .bnA j) = _
    rw [h]; exact unpack_pack code .bnA (evalBn code msg .A)
  case qB_T | qB_LB =>
    dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalEdge, edgeSrc, edgeDst]
    congr 2; funext ⟨e', he'⟩; cases e' <;> cases he'
    have h : (fun j => evalUnitLane (toUnitCode code) msg .bnB j) =
        packEdgeWord code .bnB (evalBn code msg .B) :=
      funext (fun j => evalUnitLane_toUnitCode_bn code msg .B j)
    change unpackEdgeWord code .bnB (fun j => evalUnitLane (toUnitCode code) msg .bnB j) = _
    rw [h]; exact unpack_pack code .bnB (evalBn code msg .B)
  case qU_LA | qU_LB =>
    dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalEdge, edgeSrc, edgeDst]
    congr 2; funext ⟨e', he'⟩; cases e' <;> cases he'
    have h : (fun j => evalUnitLane (toUnitCode code) msg .bnU j) =
        packEdgeWord code .bnU (evalBn code msg .U) :=
      funext (fun j => evalUnitLane_toUnitCode_bn code msg .U j)
    change unpackEdgeWord code .bnU (fun j => evalUnitLane (toUnitCode code) msg .bnU j) = _
    rw [h]; exact unpack_pack code .bnU (evalBn code msg .U)
  case qV_LC =>
    dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalEdge, edgeSrc, edgeDst]
    congr 2; funext ⟨e', he'⟩; cases e' <;> cases he'
    have h : (fun j => evalUnitLane (toUnitCode code) msg .bnV j) =
        packEdgeWord code .bnV (evalBn code msg .V) :=
      funext (fun j => evalUnitLane_toUnitCode_bn code msg .V j)
    change unpackEdgeWord code .bnV (fun j => evalUnitLane (toUnitCode code) msg .bnV j) = _
    rw [h]; exact unpack_pack code .bnV (evalBn code msg .V)
  case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
    dsimp only [evalUnitLane, toUnitCode, unpackVertexInput, evalEdge, edgeSrc, edgeDst]
    congr 2; funext ⟨e', he'⟩; cases e' <;> cases he'
    have h : (fun j => evalUnitLane (toUnitCode code) msg .bnW j) =
        packEdgeWord code .bnW (evalBn code msg .W) :=
      funext (fun j => evalUnitLane_toUnitCode_bn code msg .W j)
    change unpackEdgeWord code .bnW (fun j => evalUnitLane (toUnitCode code) msg .bnW j) = _
    rw [h]; exact unpack_pack code .bnW (evalBn code msg .W)
  all_goals rfl

lemma evalUnitSink_toUnitCode {n : ℕ} (code : NetworkCode n) (t : Sink) (msg : ∀ s, code.M s) :
    evalUnitSink (toUnitCode code) t msg = evalSink code t msg := by
  dsimp only [evalUnitSink, toUnitCode, unpackVertexInput, evalSink]
  congr 1
  funext ⟨e, he⟩
  have h : (fun i => evalUnitLane (toUnitCode code) msg e i) =
      packEdgeWord code e (evalEdge code msg e) :=
    funext (fun i => evalUnitLane_toUnitCode code msg e i)
  change unpackEdgeWord code e (fun i => evalUnitLane (toUnitCode code) msg e i) = evalEdge code msg e
  rw [h, unpack_pack]

lemma unitCodeError_toUnitCode_iff {n : ℕ} (code : NetworkCode n) (msg : ∀ s, code.M s) :
    unitCodeError (toUnitCode code) msg ↔ codeError code msg := by
  unfold unitCodeError codeError
  simp_rw [evalUnitSink_toUnitCode]
  rfl

lemma isUnitZeroError_toUnitCode {n : ℕ} (code : NetworkCode n) (hze : IsZeroError code) :
    IsUnitZeroError (toUnitCode code) := fun msg h =>
  hze msg ((unitCodeError_toUnitCode_iff code msg).mp h)

lemma unitAvgError_toUnitCode {n : ℕ} (code : NetworkCode n) :
    unitAvgError (toUnitCode code) = avgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  unfold unitAvgError avgError
  have hcard :
      (@Finset.filter (∀ s, code.M s) (fun msg => unitCodeError (toUnitCode code) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, code.M s) (codeError code)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => unitCodeError_toUnitCode_iff code msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

/-! ### Backward Simulation: `UnitNetworkCode n → NetworkCode n` -/

def applyLeg2 {n : ℕ} (uc : UnitNetworkCode n) (e : Edge) (i : Fin (edgeCap e))
    (val1 : uc.Alp (.leg1 ⟨e, i⟩)) : uc.Alp (.leg2 ⟨e, i⟩) :=
  uc.enc (.leg2 ⟨e, i⟩) (fun ⟨ue, hue⟩ =>
    match ue, hue with
    | .leg1 l', h' => by
        have hl : l' = ⟨e, i⟩ := UnitVertex.mid.inj h'
        exact hl ▸ val1)

def liftVertexInputToUnit {n : ℕ} (uc : UnitNetworkCode n) :
    ∀ v : Vertex, VertexInput uc.M (fun e => (i : Fin (edgeCap e)) → uc.Alp (.leg1 ⟨e, i⟩)) v →
      UnitVertexInput uc.M uc.Alp (.orig v)
  | .src _, m => m
  | .pNode _, inp => fun ⟨ue, hue⟩ =>
      match ue, hue with
      | .leg2 ⟨e', i'⟩, h' => applyLeg2 uc e' i' (inp ⟨e', UnitVertex.orig.inj h'⟩ i')
  | .qNode _, inp => fun ⟨ue, hue⟩ =>
      match ue, hue with
      | .leg2 ⟨e', i'⟩, h' => applyLeg2 uc e' i' (inp ⟨e', UnitVertex.orig.inj h'⟩ i')
  | .sink _, inp => fun ⟨ue, hue⟩ =>
      match ue, hue with
      | .leg2 ⟨e', i'⟩, h' => applyLeg2 uc e' i' (inp ⟨e', UnitVertex.orig.inj h'⟩ i')

def fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) : NetworkCode n where
  M := uc.M
  instFinM := uc.instFinM
  instNeM := uc.instNeM
  Alp := fun e => (i : Fin (edgeCap e)) → uc.Alp (.leg1 ⟨e, i⟩)
  instFinAlp := fun e =>
    letI : ∀ i : Fin (edgeCap e), Fintype (uc.Alp (.leg1 ⟨e, i⟩)) := fun i => uc.instFinAlp (.leg1 ⟨e, i⟩)
    inferInstance
  cap_ok := fun e => by
    let _ : ∀ i : Fin (edgeCap e), Fintype (uc.Alp (.leg1 ⟨e, i⟩)) := fun i => uc.instFinAlp (.leg1 ⟨e, i⟩)
    rw [Fintype.card_pi]
    calc ∏ i : Fin (edgeCap e), Fintype.card (uc.Alp (.leg1 ⟨e, i⟩))
        ≤ ∏ _i : Fin (edgeCap e), 2 ^ n :=
          Finset.prod_le_prod (fun i _ => uc.cap_ok (.leg1 ⟨e, i⟩))
      _ = (2 ^ n) ^ (edgeCap e) := by simp
      _ = 2 ^ (n * edgeCap e) := (pow_mul 2 n (edgeCap e)).symm
  enc := fun e inp i => uc.enc (.leg1 ⟨e, i⟩) (liftVertexInputToUnit uc (edgeSrc e) inp)
  dec := fun t inp => uc.dec t (liftVertexInputToUnit uc (.sink t) inp)

private lemma applyLeg2_evalBn_fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) (msg : ∀ s, uc.M s)
    (E : Bottleneck) (j : Fin (edgeCap (bnEdge E))) :
    applyLeg2 uc (bnEdge E) j (evalBn (fromUnitCode uc) msg E j) =
      evalUnitLane uc msg (bnEdge E) j := by
  cases E <;>
  · dsimp only [applyLeg2, evalBn, fromUnitCode, liftVertexInputToUnit, evalUnitLane, bnEdge,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 l =>
        cases hue
        dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = _ := UnitVertex.orig.inj hue'
            cases e' <;> cases hd <;> rfl
    | leg2 _ => cases hue

lemma applyLeg2_evalEdge_fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) (msg : ∀ s, uc.M s)
    (e : Edge) (i : Fin (edgeCap e)) :
    applyLeg2 uc e i (evalEdge (fromUnitCode uc) msg e i) = evalUnitLane uc msg e i := by
  have hbn_only : ∀ E e', edgeDst e' = .qNode E → e' = bnEdge E := by
    intro E e' h; cases E <;> cases e' <;> cases h <;> rfl
  cases e
  case bnA => exact applyLeg2_evalBn_fromUnitCode uc msg .A i
  case bnB => exact applyLeg2_evalBn_fromUnitCode uc msg .B i
  case bnU => exact applyLeg2_evalBn_fromUnitCode uc msg .U i
  case bnV => exact applyLeg2_evalBn_fromUnitCode uc msg .V i
  case bnW => exact applyLeg2_evalBn_fromUnitCode uc msg .W i
  case qA_T | qA_LA =>
    dsimp only [applyLeg2, evalEdge, fromUnitCode, liftVertexInputToUnit, evalUnitLane,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 _ =>
        cases hue; dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = .qNode .A := UnitVertex.orig.inj hue'
            have heq := hbn_only .A e' hd; subst heq
            exact applyLeg2_evalBn_fromUnitCode uc msg .A i'
    | leg2 _ => cases hue
  case qB_T | qB_LB =>
    dsimp only [applyLeg2, evalEdge, fromUnitCode, liftVertexInputToUnit, evalUnitLane,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 _ =>
        cases hue; dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = .qNode .B := UnitVertex.orig.inj hue'
            have heq := hbn_only .B e' hd; subst heq
            exact applyLeg2_evalBn_fromUnitCode uc msg .B i'
    | leg2 _ => cases hue
  case qU_LA | qU_LB =>
    dsimp only [applyLeg2, evalEdge, fromUnitCode, liftVertexInputToUnit, evalUnitLane,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 _ =>
        cases hue; dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = .qNode .U := UnitVertex.orig.inj hue'
            have heq := hbn_only .U e' hd; subst heq
            exact applyLeg2_evalBn_fromUnitCode uc msg .U i'
    | leg2 _ => cases hue
  case qV_LC =>
    dsimp only [applyLeg2, evalEdge, fromUnitCode, liftVertexInputToUnit, evalUnitLane,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 _ =>
        cases hue; dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = .qNode .V := UnitVertex.orig.inj hue'
            have heq := hbn_only .V e' hd; subst heq
            exact applyLeg2_evalBn_fromUnitCode uc msg .V i'
    | leg2 _ => cases hue
  case qW_TX | qW_TY | qW_TC | qW_LA | qW_LB | qW_LC =>
    dsimp only [applyLeg2, evalEdge, fromUnitCode, liftVertexInputToUnit, evalUnitLane,
      edgeSrc, edgeDst, unitEdgeSrc, unitEdgeDst]
    congr 1; funext ⟨ue, hue⟩
    cases ue with
    | leg1 _ =>
        cases hue; dsimp only
        congr 1; funext ⟨ue', hue'⟩
        cases ue' with
        | leg1 _ => cases hue'
        | leg2 l' =>
            rcases l' with ⟨e', i'⟩
            have hd : edgeDst e' = .qNode .W := UnitVertex.orig.inj hue'
            have heq := hbn_only .W e' hd; subst heq
            exact applyLeg2_evalBn_fromUnitCode uc msg .W i'
    | leg2 _ => cases hue
  all_goals rfl

lemma evalSink_fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) (t : Sink) (msg : ∀ s, uc.M s) :
    evalSink (fromUnitCode uc) t msg = evalUnitSink uc t msg := by
  dsimp only [evalSink, fromUnitCode, liftVertexInputToUnit, evalUnitSink]
  congr 1
  funext ⟨ue, hue⟩
  cases ue with
  | leg1 l => cases hue
  | leg2 l =>
      rcases l with ⟨e', i'⟩
      have hd : edgeDst e' = .sink t := UnitVertex.orig.inj hue
      exact applyLeg2_evalEdge_fromUnitCode uc msg e' i'

lemma codeError_fromUnitCode_iff {n : ℕ} (uc : UnitNetworkCode n) (msg : ∀ s, uc.M s) :
    codeError (fromUnitCode uc) msg ↔ unitCodeError uc msg := by
  unfold codeError unitCodeError
  simp_rw [evalSink_fromUnitCode]
  rfl

lemma isZeroError_fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) (hze : IsUnitZeroError uc) :
    IsZeroError (fromUnitCode uc) := fun msg h =>
  hze msg ((codeError_fromUnitCode_iff uc msg).mp h)

lemma avgError_fromUnitCode {n : ℕ} (uc : UnitNetworkCode n) :
    avgError (fromUnitCode uc) = unitAvgError uc := by
  classical
  let _ : ∀ s, Fintype (uc.M s) := uc.instFinM
  unfold avgError unitAvgError
  have hcard :
      (@Finset.filter (∀ s, uc.M s) (fun msg => codeError (fromUnitCode uc) msg)
        (Classical.decPred _) Finset.univ).card =
      (@Finset.filter (∀ s, uc.M s) (unitCodeError uc)
        (Classical.decPred _) Finset.univ).card := by
    congr 1; ext msg
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => codeError_fromUnitCode_iff uc msg)
  congr 1
  convert congrArg (Nat.cast (R := ℝ)) hcard
  · rfl
  · rename_i h; rw [eq_of_heq h]

theorem unitZeroErrorRegion_eq : UnitZeroErrorRegion = ZeroErrorRegion := by
  unfold UnitZeroErrorRegion ZeroErrorRegion
  congr 1
  ext r
  constructor
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    exact ⟨hnn, n, hmono, hpos, fun k => fromUnitCode (codes k),
      fun k => isZeroError_fromUnitCode (codes k) (hze k), hrate⟩
  · rintro ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    exact ⟨hnn, n, hmono, hpos, fun k => toUnitCode (codes k),
      fun k => isUnitZeroError_toUnitCode (codes k) (hze k), hrate⟩

theorem unitVanishingErrorRegion_eq : UnitVanishingErrorRegion = VanishingErrorRegion := by
  unfold UnitVanishingErrorRegion VanishingErrorRegion
  congr 1
  ext r
  constructor
  · rintro ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
    refine ⟨hnn, n, hmono, hpos, fun k => fromUnitCode (codes k), ?_, hrate⟩
    simpa only [avgError_fromUnitCode] using herr
  · rintro ⟨hnn, n, hmono, hpos, codes, herr, hrate⟩
    refine ⟨hnn, n, hmono, hpos, fun k => toUnitCode (codes k), ?_, hrate⟩
    simpa only [unitAvgError_toUnitCode] using herr

theorem equalRateAndUnitEdge_proof : equalRateAndUnitEdgeStmt :=
  ⟨card_equalRateIdx, isGreatest_equalRateVan, isGreatest_equalRateZero,
   card_unitVertex, card_unitEdge, unitVanishingErrorRegion_eq, unitZeroErrorRegion_eq⟩

end DirectedCoding.Network.EqualRateUnitEdge
