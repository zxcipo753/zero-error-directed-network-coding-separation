module
public import DirectedCoding.Network.ZeroErrorConverse
public import DirectedCoding.Network.VanishingCode

@[expose] public section
noncomputable section
namespace DirectedCoding
open DirectedCoding.Network.SpecDefs DirectedCoding.Network.GraphModel
open DirectedCoding.Network.GF8Field DirectedCoding.Network.VanishingCode
open Finset Filter

theorem individual_all (n : ℕ) (d : NetworkCode n) (s : Source) :
    (1 - avgError d) * (@Fintype.card (d.M s) (d.instFinM s) : ℝ) ≤
      (2 : ℝ) ^ (n * srcCap s) := by
  by_cases h : avgError d < 1
  · exact individual_rate_bound n d h s
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
    (Nat.cast_nonneg _)).trans (by positivity)

open scoped Classical in
def mistakes {n : ℕ} (d : NetworkCode n) (t : Sink) :=
  letI := d.instFinM
  univ.filter fun m : ∀ s, d.M s => evalSink d t m ≠ trueDemand m t

def sinkError {n : ℕ} (d : NetworkCode n) (t : Sink) : ℝ :=
  letI := d.instFinM
  ((mistakes d t).card : ℝ) / Fintype.card (∀ s, d.M s)

theorem error_bounds {n : ℕ} (d : NetworkCode n) :
    (∀ t, 0 ≤ sinkError d t ∧ sinkError d t ≤ avgError d) ∧
    avgError d ≤ ∑ t, sinkError d t := by
  classical
  let _ := d.instFinM
  have h : univ.filter (codeError d) = univ.biUnion (mistakes d) := by
    ext m
    simp [mistakes,codeError]
  unfold avgError sinkError
  rw [h]
  constructor
  · intro t
    refine ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
      (Nat.cast_nonneg _)⟩
    exact fun x hx => mem_biUnion.mpr ⟨t,mem_univ _,hx⟩
  · rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_biUnion_le

theorem error_equivalence (n : ℕ → ℕ) (d : ∀ i, NetworkCode (n i)) :
    Tendsto (fun i => avgError (d i)) atTop (nhds 0) ↔
      ∀ t, Tendsto (fun i => sinkError (d i) t) atTop (nhds 0) := by
  constructor
  · exact fun h t => squeeze_zero (fun i => ((error_bounds (d i)).1 t).1)
      (fun i => ((error_bounds (d i)).1 t).2) h
  · intro h
    apply squeeze_zero (fun i => avgError_nonneg (d i)) (fun i => (error_bounds (d i)).2)
    simpa using tendsto_finsetSum univ (fun t _ => h t)

/-- A tape can have any sample space. At a fixed block length its bad-tuple
count induces a finite distribution. Only that pushforward law is used. -/
def inputs {n : ℕ} (d : NetworkCode n) : ℕ :=
  letI := d.instFinM
  Fintype.card (∀ s, d.M s)

open scoped Classical in
def failures {n : ℕ} (d : NetworkCode n) : ℕ :=
  letI := d.instFinM
  (univ.filter (codeError d)).card

theorem tape_fix {n : ℕ} {Ω : Type} (d : Ω → NetworkCode n)
    (N : ℕ) (same : ∀ ω, inputs (d ω) = N)
    (p : Fin (N+1) → ℝ) (nonneg : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (support : ∀ i, 0 < p i → ∃ ω, failures (d ω) = i.val) :
    ∃ ω, avgError (d ω) ≤ ∑ i, p i * ((i.val : ℝ) / N) ∧
      ((∑ i, p i * ((i.val : ℝ) / N)) = 0 → IsZeroError (d ω)) := by
  let e := ∑ i, p i * ((i.val : ℝ) / N)
  have hex : ∃ i, 0 < p i ∧ (i.val : ℝ) / N ≤ e := by
    by_contra! bad
    have somePos : ∃ i, 0 < p i := by
      by_contra! hn
      have z := sum_nonpos (s := univ) (fun i _ => hn i)
      linarith
    obtain ⟨j,hj⟩ := somePos
    have lt : ∑ i, p i * e < e := by
      apply sum_lt_sum
      · intro i _
        rcases (nonneg i).eq_or_lt with hi|hi
        · rw [← hi,zero_mul,zero_mul]
        · exact mul_le_mul_of_nonneg_left (bad i hi).le hi.le
      · exact ⟨j,mem_univ _,mul_lt_mul_of_pos_left (bad j hj) hj⟩
    rw [← sum_mul,norm,one_mul] at lt
    exact (lt_irrefl _ lt)
  obtain ⟨i,hi,le⟩ := hex
  obtain ⟨ω,hw⟩ := support i hi
  have he : avgError (d ω) ≤ e := by
    change (failures (d ω) : ℝ) / (inputs (d ω) : ℝ) ≤ _
    rw [hw,same]
    exact le
  exact ⟨ω,he,fun z => isZeroError_of_avgError_eq_zero _
    (le_antisymm (he.trans z.le) (avgError_nonneg _))⟩

def zeroPoints {n : ℕ} (a b : VecGF8 n) : ∀ s, fieldMsgType n s :=
  mkMsg (M := fieldMsgType n) (a,b) 0 0 (0,0)

theorem slope_collision (n : ℕ) (hn : 0 < n) (H : SyndromeMatrix n) (b : VecGF8 n) :
    ∃ a a' : VecGF8 n, a ≠ a' ∧
      evalBn (fieldVanishingCode H) (zeroPoints a b) .A =
        evalBn (fieldVanishingCode H) (zeroPoints a' b) .A ∧
      evalBn (fieldVanishingCode H) (zeroPoints a b) .B =
        evalBn (fieldVanishingCode H) (zeroPoints a' b) .B ∧
      evalSink (fieldVanishingCode H) .T (zeroPoints a b) =
        evalSink (fieldVanishingCode H) .T (zeroPoints a' b) := by
  have lt : Fintype.card (Fin (2*n) → ZMod 2) < Fintype.card (VecGF8 n) := by
    rw [card_vecGF8, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨a,a',ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : VecGF8 n => H.mulVec (Function.uncurry x)) lt
  have z (x : VecGF8 n) : vecMul x 0 = 0 := by funext i; exact gf8Mul_zero _
  have ha : evalBn (fieldVanishingCode H) (zeroPoints a b) .A =
      evalBn (fieldVanishingCode H) (zeroPoints a' b) .A := by
    change ((0 : VecGF8 n), vecMul a 0 + b, H.mulVec (Function.uncurry a)) =
      (0, vecMul a' 0 + b, H.mulVec (Function.uncurry a'))
    rw [e,z,z]
  have hb : evalBn (fieldVanishingCode H) (zeroPoints a b) .B =
      evalBn (fieldVanishingCode H) (zeroPoints a' b) .B := by
    change ((0 : VecGF8 n),vecMul a 0 + b) = (0,vecMul a' 0 + b)
    rw [z,z]
  refine ⟨a,a',ne,ha,hb,?_⟩
  unfold evalSink
  congr 1
  funext ⟨l,h⟩
  cases l <;> cases h
  · exact ha
  · exact hb

end DirectedCoding
