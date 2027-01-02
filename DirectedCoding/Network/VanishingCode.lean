module

public import DirectedCoding.Network.GraphModel
public import DirectedCoding.Network.GF8Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace DirectedCoding.Network.VanishingCode

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel
open DirectedCoding.Network.GF8Field

/-!
# Section 4: Random Syndrome Matrix (Lemma 3) and Full-Box Vanishing-Error Achievability
-/

/-! ## Lemma 3: Random Binary $2n \times 12n$ Matrix Bound -/

lemma card_kernel_matrices {n : ℕ} (v : Fin (4 * n) × Fin 3 → ZMod 2) (hv : v ≠ 0) :
    2 ^ (2 * n) * (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec v = 0)).card =
      Fintype.card (SyndromeMatrix n) := by
  classical
  have hex : ∃ j₀, v j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hvj₀ : v j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
  let shift (u : Fin (2 * n) → ZMod 2) (H : SyndromeMatrix n) : SyndromeMatrix n :=
    fun r j => if j = j₀ then H r j + u r else H r j
  have hshift_mulVec : ∀ u H, (shift u H).mulVec v = H.mulVec v + u := by
    intro u H
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, shift]
    have hsplit : ∀ j, (if j = j₀ then H r j + u r else H r j) * v j =
        H r j * v j + if j = j₀ then u r else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [hvj₀]
      · simp [hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hshift_self : ∀ u H, shift u (shift u H) = H := by
    intro u H
    funext r j
    simp only [shift]
    by_cases hj : j = j₀
    · subst hj; simp [add_assoc, zmod2_add_self]
    · simp [hj]
  let e : (Fin (2 * n) → ZMod 2) × {H : SyndromeMatrix n // H.mulVec v = 0} ≃ SyndromeMatrix n :=
    { toFun := fun p => shift p.1 p.2.1
      invFun := fun H => (H.mulVec v, ⟨shift (H.mulVec v) H, by
        rw [hshift_mulVec]
        funext r; exact zmod2_add_self _⟩)
      left_inv := fun ⟨u, ⟨H, hH⟩⟩ => by
        have h1 : (shift u H).mulVec v = u := by rw [hshift_mulVec, hH, zero_add]
        apply Prod.ext
        · exact h1
        · apply Subtype.ext; dsimp only; rw [h1, hshift_self]
      right_inv := fun H => hshift_self (H.mulVec v) H }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_subtype] at hcard
  exact hcard

lemma card_supported_gf8 {n : ℕ} (E : Finset (Fin (4 * n))) :
    Fintype.card {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} = 2 ^ (3 * E.card) := by
  classical
  let e : {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} ≃ (E → GF8) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun f => ⟨fun i => if hi : i ∈ E then f ⟨i, hi⟩ else 0,
        fun i hi => dite_eq_right_iff.mpr (fun h => absurd h hi)⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ E
        · simp [hi]
        · simp [hi, hv i hi]
      right_inv := fun f => by
        funext ⟨i, hi⟩; simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_fun, card_gf8, Fintype.card_coe]
  calc 8 ^ E.card = (2 ^ 3) ^ E.card := by norm_num
    _ = 2 ^ (3 * E.card) := (pow_mul 2 3 E.card).symm

lemma bad_matrix_frac_bound {n : ℕ} (E : Finset (Fin (4 * n)))
    [DecidablePred (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)] :
    ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card : ℝ) /
      (Fintype.card (SyndromeMatrix n) : ℝ) ≤
      min 1 ((2 : ℝ) ^ (3 * E.card) / (2 : ℝ) ^ (2 * n)) := by
  have hMpos : (0 : ℝ) < Fintype.card (SyndromeMatrix n) := by
    exact_mod_cast Fintype.card_pos (α := SyndromeMatrix n)
  apply le_min
  · rw [div_le_one hMpos]
    exact_mod_cast Finset.card_le_univ _
  · let _ : DecidablePred (fun v : Fin (4 * n) → GF8 => (∀ i, i ∉ E → v i = 0) ∧ v ≠ 0) :=
      Classical.decPred _
    let Supp := Finset.univ.filter (fun v : Fin (4 * n) → GF8 => (∀ i, i ∉ E → v i = 0) ∧ v ≠ 0)
    have hsub : Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E) ⊆
        Supp.biUnion (fun v => Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)) := by
      intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndromeGoodOn, not_forall] at hH
      rcases hH with ⟨v, hvSupp, hvKer, hvNe⟩
      simp only [Finset.mem_biUnion, Supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, ⟨hvSupp, hvNe⟩, hvKer⟩
    have hcard_le : (Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card * 2 ^ (2 * n) ≤
        2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := by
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
              intro h0
              apply hv.2
              funext i j
              exact congrFun h0 (i, j)
            exact card_kernel_matrices (Function.uncurry v) hvnz
        _ = Supp.card * Fintype.card (SyndromeMatrix n) := by simp
        _ ≤ 2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := by
            apply Nat.mul_le_mul_right
            have hle : Supp.card ≤ Fintype.card {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} := by
              classical
              rw [Fintype.card_subtype]
              exact Finset.card_le_card (fun v hv => by
                simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact hv.1)
            rwa [card_supported_gf8 E] at hle
    have hR : ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card : ℝ) *
        (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (3 * E.card) * (Fintype.card (SyndromeMatrix n) : ℝ) := by
      exact_mod_cast hcard_le
    rw [div_le_div_iff₀ hMpos (by positivity)]
    linarith

lemma scalar_min_bound (n j : ℕ) :
    min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ≤
      (3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
  have hL_nn : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) := by positivity
  have hR_nn : 0 ≤ (3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by positivity
  suffices hcube : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤
      ((3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 3 by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hR_nn (by norm_num : 3 ≠ 0)
    linarith
  have hR3 : ((3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 3 =
      (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) := by
    rw [mul_pow, ← pow_mul, mul_comm j 3]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 * (n : ℝ)) / 3 * (3 : ℕ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hR3]
  by_cases hcmp : 3 * j ≤ 2 * n
  · set k := 2 * n - 3 * j
    have hk : 2 * n = 3 * j + k := by omega
    have h1 : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤
        ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ^ 3 :=
      pow_le_pow_left₀ hL_nn (min_le_right _ _) 3
    have h2 : ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ^ 3 = (1 / 8 : ℝ) ^ k := by
      rw [hk, pow_add, div_pow]
      have hpos : (2 : ℝ) ^ (3 * j) ≠ 0 := by positivity
      have : ((2 : ℝ) ^ (3 * j) / ((2 : ℝ) ^ (3 * j) * (2 : ℝ) ^ k)) = 1 / (2 : ℝ) ^ k := by
        field_simp [hpos]
      rw [← div_pow, this, one_div_pow, ← pow_mul, mul_comm k 3, pow_mul]
      norm_num
      rw [one_div_pow, one_div]
    have h3 : (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) = (2 / 3 : ℝ) ^ k := by
      rw [hk, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [h3]
    calc (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3
        ≤ (1 / 8 : ℝ) ^ k := by linarith
      _ ≤ (2 / 3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  · push Not at hcmp
    set k := 3 * j - 2 * n
    have hk : 3 * j = 2 * n + k := by omega
    have h1 : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤ 1 := by
      calc (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3
          ≤ 1 ^ 3 := pow_le_pow_left₀ hL_nn (min_le_left _ _) 3
        _ = 1 := by norm_num
    have h3 : (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) = (3 / 2 : ℝ) ^ k := by
      rw [hk, pow_add, mul_comm ((3 / 2 : ℝ) ^ (2 * n)), mul_assoc, ← mul_pow]
      norm_num
    rw [h3]
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

lemma sum_coincidence_moment (n : ℕ) :
    (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
      (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card) /
      (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) =
      (17 / 16 : ℝ) ^ (4 * n) := by
  have hinner : ∀ x : Fin (4 * n) → GF8,
      ∑ y : Fin (4 * n) → GF8, (3 / 2 : ℝ) ^ (coincidenceSet x y).card = (17 / 2 : ℝ) ^ (4 * n) := by
    intro x
    have hprod : ∀ y : Fin (4 * n) → GF8,
        (3 / 2 : ℝ) ^ (coincidenceSet x y).card =
          ∏ i : Fin (4 * n), (if x i = y i then (3 / 2 : ℝ) else 1) := by
      intro y
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i y => if x i = y then (3 / 2 : ℝ) else 1)]
    have hcoord : ∀ i : Fin (4 * n),
        (∑ y : GF8, if x i = y then (3 / 2 : ℝ) else 1) = 17 / 2 := by
      intro i
      have hsplit : ∑ y : GF8, (if x i = y then (3 / 2 : ℝ) else 1) =
          ∑ y : GF8, ((1 : ℝ) + if y = x i then (1 / 2 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro y _
        by_cases h : x i = y
        · subst h; simp; norm_num
        · have h' : y ≠ x i := fun heq => h heq.symm
          simp [h, h']
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_gf8]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    simp [hcoord, div_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun,
      card_gf8, Fintype.card_fin]
  push_cast
  have h8 : (8 : ℝ) ^ (4 * n) ≠ 0 := by positivity
  calc (8 : ℝ) ^ (4 * n) * (17 / 2 : ℝ) ^ (4 * n) / ((8 : ℝ) ^ (4 * n) * (8 : ℝ) ^ (4 * n))
      = (17 / 2 : ℝ) ^ (4 * n) / (8 : ℝ) ^ (4 * n) := by
          rw [mul_div_mul_left _ _ h8]
    _ = ((17 / 2 : ℝ) / 8) ^ (4 * n) := (div_pow _ _ _).symm
    _ = (17 / 16 : ℝ) ^ (4 * n) := by norm_num

lemma rho_pow_bound (n : ℕ) :
    (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := by
  have hL_nn : 0 ≤ (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by positivity
  have hR_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := by positivity
  suffices h27 : ((17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 27 ≤
      ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ 27 by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hR_nn (by norm_num : 27 ≠ 0)
    linarith
  have hL27 : ((17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 27 =
      ((17 / 16 : ℝ) ^ 108 * (2 / 3 : ℝ) ^ 18) ^ n := by
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast _ 27, ← Real.rpow_mul (by positivity)]
    have hexp : (2 * (n : ℝ)) / 3 * (27 : ℕ) = ((18 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul]
    congr 1; congr 1; ring
  have hR27 : ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ 27 = (1 / 2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 27, ← Real.rpow_mul (by norm_num)]
    have hexp : (-(n : ℝ) / 27) * (27 : ℕ) = -(n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
  rw [hL27, hR27]
  apply pow_le_pow_left₀ (by positivity)
  norm_num

theorem lemSyndromeExistence_proof : lemSyndromeExistenceStmt := by
  intro n _hn
  classical
  have hMpos : (0 : ℝ) < Fintype.card (SyndromeMatrix n) := by
    exact_mod_cast Fintype.card_pos (α := SyndromeMatrix n)
  have hXYpos : (0 : ℝ) < Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) := by
    exact_mod_cast Fintype.card_pos (α := (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8))
  -- Double counting average of syndromeFailFrac over all H
  have havg : (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 27) := by
    have hswap : (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) =
        (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
          ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
            (Fintype.card (SyndromeMatrix n) : ℝ)) /
          (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) := by
      unfold syndromeFailFrac
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      ring
    rw [hswap]
    calc (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
            ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
              (Fintype.card (SyndromeMatrix n) : ℝ)) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)
        ≤ (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
            (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hXYpos)
          apply Finset.sum_le_sum; intro p _
          exact le_trans (bad_matrix_frac_bound (coincidenceSet p.1 p.2))
            (scalar_min_bound n (coincidenceSet p.1 p.2).card)
      _ = ((∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
              (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)) *
            (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ = (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
          rw [sum_coincidence_moment n]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := rho_pow_bound n
  by_contra hno
  push Not at hno
  have hgt : (2 : ℝ) ^ (-(n : ℝ) / 27) <
      (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) := by
    rw [lt_div_iff₀ hMpos]
    have hlt : ∑ _H : SyndromeMatrix n, (2 : ℝ) ^ (-(n : ℝ) / 27) <
        ∑ H : SyndromeMatrix n, syndromeFailFrac H := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro H _; exact hno H
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hlt
  linarith

/-! ## Negative Control (`X = Y = 0` Ambiguity: `syndromeFailFrac H > 0`) -/

theorem syndromeFailFrac_pos (n : ℕ) (hn : 0 < n) (H : SyndromeMatrix n) :
    0 < syndromeFailFrac H := by
  classical
  unfold syndromeFailFrac
  have hXYpos : (0 : ℝ) < Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) := by
    exact_mod_cast Fintype.card_pos (α := (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8))
  apply div_pos _ hXYpos
  have hlt : Fintype.card (Fin (2 * n) → ZMod 2) < Fintype.card (Fin (4 * n) → GF8) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, card_gf8, Fintype.card_fin, Fintype.card_fin]
    have : 8 ^ (4 * n) = 2 ^ (12 * n) := by
      calc 8 ^ (4 * n) = (2 ^ 3) ^ (4 * n) := by norm_num
        _ = 2 ^ (12 * n) := by rw [← pow_mul]; congr 1; ring
    rw [this]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin (4 * n) → GF8 => H.mulVec (Function.uncurry v)) hlt
  have hbad0 : ¬ syndromeGoodOn H (coincidenceSet (0 : Fin (4 * n) → GF8) 0) := by
    intro hgood
    have hvne : v₁ + v₂ ≠ 0 := by
      intro h0; apply hne; funext i
      exact (gf8_eq_iff_add_eq_zero (v₁ i) (v₂ i)).mpr (congrFun h0 i)
    have hker : H.mulVec (Function.uncurry (v₁ + v₂)) = 0 := by
      have hun : Function.uncurry (v₁ + v₂) = Function.uncurry v₁ + Function.uncurry v₂ := by
        funext ⟨i, j⟩; rfl
      rw [hun, Matrix.mulVec_add, heq]
      funext r; exact zmod2_add_self _
    have hsupp : ∀ i, i ∉ coincidenceSet (0 : Fin (4 * n) → GF8) 0 → (v₁ + v₂) i = 0 := by
      intro i hi; simp [coincidenceSet] at hi
    exact hvne (hgood (v₁ + v₂) hsupp hker)
  have hposCard : 0 < (Finset.univ.filter (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card := by
    exact Finset.card_pos.mpr ⟨(0, 0), by simp [hbad0]⟩
  convert (Nat.cast_pos.mpr hposCard : (0 : ℝ) < _)

/-! ## Explicit Section 4 Vanishing-Error `NetworkCode n` at the Full Corner $b$ -/

abbrev VecGF8 (n : ℕ) : Type := Fin (4 * n) → GF8

def vecMul {n : ℕ} (a b : VecGF8 n) : VecGF8 n := fun i => gf8Mul (a i) (b i)

def packPairs {n : ℕ} (x y : VecGF8 n) : Fin n → Fin 4 → UnorderedPairGF8 :=
  fun b j => mkUnorderedPair (x ⟨4 * b.val + j.val, by omega⟩) (y ⟨4 * b.val + j.val, by omega⟩)

def unpackPairSum {n : ℕ} (v : Fin n → Fin 4 → UnorderedPairGF8) : VecGF8 n :=
  fun i => unorderedPairSum (v ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩)

def unpackPairMul {n : ℕ} (v : Fin n → Fin 4 → UnorderedPairGF8) : VecGF8 n :=
  fun i => unorderedPairMul (v ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩)

lemma unpackPairSum_pack {n : ℕ} (x y : VecGF8 n) : unpackPairSum (packPairs x y) = x + y := by
  funext i
  dsimp only [unpackPairSum, packPairs, Pi.add_apply]
  rw [unorderedPairSum_mk]
  have hi : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * n)) = i := by
    apply Fin.ext; dsimp only; omega
  rw [hi]

lemma unpackPairMul_pack {n : ℕ} (x y : VecGF8 n) : unpackPairMul (packPairs x y) = vecMul x y := by
  funext i
  dsimp only [unpackPairMul, packPairs, vecMul]
  rw [unorderedPairMul_mk]
  have hi : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * n)) = i := by
    apply Fin.ext; dsimp only; omega
  rw [hi]

abbrev fieldMsgType (n : ℕ) : Source → Type
  | .C => VecGF8 n × VecGF8 n
  | .X => VecGF8 n
  | .Y => VecGF8 n
  | .K => VecGF8 n × VecGF8 n

abbrev fieldEdgeAlp (n : ℕ) : Edge → Type
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => VecGF8 n × VecGF8 n
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => VecGF8 n
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => VecGF8 n
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => VecGF8 n × VecGF8 n
  | .bnA | .qA_T | .qA_LA => VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2)
  | .bnB | .qB_T | .qB_LB => VecGF8 n × VecGF8 n
  | .bnU | .qU_LA | .qU_LB => VecGF8 n
  | .bnV | .qV_LC => Fin n → Fin 4 → UnorderedPairGF8
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => VecGF8 n × VecGF8 n

abbrev fieldMsgFin (n : ℕ) : (s : Source) → Fintype (fieldMsgType n s)
  | .C => inferInstance
  | .X => inferInstance
  | .Y => inferInstance
  | .K => inferInstance

lemma fieldMsgNe (n : ℕ) : (s : Source) → Nonempty (fieldMsgType n s)
  | .C => inferInstance
  | .X => inferInstance
  | .Y => inferInstance
  | .K => inferInstance

abbrev fieldEdgeFin (n : ℕ) : (e : Edge) → Fintype (fieldEdgeAlp n e)
  | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inferInstance
  | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inferInstance
  | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inferInstance
  | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inferInstance
  | .bnA | .qA_T | .qA_LA => inferInstance
  | .bnB | .qB_T | .qB_LB => inferInstance
  | .bnU | .qU_LA | .qU_LB => inferInstance
  | .bnV | .qV_LC => inferInstance
  | .bnW | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inferInstance

lemma card_vecGF8 (n : ℕ) : Fintype.card (VecGF8 n) = 2 ^ (12 * n) := by
  rw [Fintype.card_fun, card_gf8, Fintype.card_fin]
  calc 8 ^ (4 * n) = (2 ^ 3) ^ (4 * n) := by norm_num
    _ = 2 ^ (12 * n) := by rw [← pow_mul]; congr 1; ring

lemma card_fieldMsgType (n : ℕ) (s : Source) :
    @Fintype.card (fieldMsgType n s) (fieldMsgFin n s) = 2 ^ (n * srcCap s) := by
  cases s <;> dsimp only [fieldMsgType, fieldMsgFin, srcCap]
  · rw [Fintype.card_prod, card_vecGF8, ← pow_add]; congr 1; ring
  · rw [card_vecGF8]; congr 1; ring
  · rw [card_vecGF8]; congr 1; ring
  · rw [Fintype.card_prod, card_vecGF8, ← pow_add]; congr 1; ring

lemma card_fieldEdgeAlp_le (n : ℕ) (e : Edge) :
    @Fintype.card (fieldEdgeAlp n e) (fieldEdgeFin n e) ≤ 2 ^ (n * edgeCap e) := by
  cases e <;> dsimp only [fieldEdgeAlp, fieldEdgeFin, edgeCap, srcCap, bnCap]
  all_goals first
    | (rw [Fintype.card_prod, card_vecGF8, ← pow_add]; apply le_of_eq; congr 1; ring)
    | (rw [card_vecGF8]; apply le_of_eq; congr 1; ring)
    | (rw [Fintype.card_prod, Fintype.card_prod, card_vecGF8, Fintype.card_fun, ZMod.card,
           Fintype.card_fin, ← pow_add, ← pow_add]; apply le_of_eq; congr 1; ring)
    | (rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
       calc (Fintype.card UnorderedPairGF8 ^ 4) ^ n
           ≤ (2 ^ 21) ^ n := by
             apply Nat.pow_le_pow_left
             rw [card_unorderedPairGF8]; norm_num
         _ = 2 ^ (n * 21) := by rw [← pow_mul]; congr 1; ring)

noncomputable def decodeT_field {n : ℕ} (H : SyndromeMatrix n)
    (aWord : VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2))
    (bWord : VecGF8 n × VecGF8 n) :
    (VecGF8 n × VecGF8 n) × VecGF8 n × VecGF8 n :=
  open Classical in
  let x := aWord.1
  let vA := aWord.2.1
  let syn := aWord.2.2
  let y := bWord.1
  let vB := bWord.2
  let αKnown : VecGF8 n := fun i =>
    if x i = y i then 0 else gf8Mul (vA i + vB i) (gf8Inv (x i + y i))
  let target : Fin (2 * n) → ZMod 2 := syn + H.mulVec (Function.uncurry αKnown)
  let αErased : VecGF8 n :=
    if h : ∃ u : VecGF8 n, (∀ i, i ∉ coincidenceSet x y → u i = 0) ∧
        H.mulVec (Function.uncurry u) = target
    then Classical.choose h
    else 0
  let αRec : VecGF8 n := αKnown + αErased
  let βRec : VecGF8 n := vA + vecMul αRec x
  ((αRec, βRec), x, y)

lemma decodeT_field_exact {n : ℕ} (H : SyndromeMatrix n)
    (α β x y : VecGF8 n) (hgood : syndromeGoodOn H (coincidenceSet x y)) :
    decodeT_field H (x, vecMul α x + β, H.mulVec (Function.uncurry α)) (y, vecMul α y + β) =
      ((α, β), x, y) := by
  classical
  dsimp only [decodeT_field]
  set αKnown : VecGF8 n := fun i =>
    if x i = y i then 0
    else gf8Mul ((vecMul α x + β) i + (vecMul α y + β) i) (gf8Inv (x i + y i))
  let αTrueErased : VecGF8 n := fun i => if x i = y i then α i else 0
  have hknown_eq : ∀ i, αKnown i = if x i = y i then 0 else α i := by
    intro i
    dsimp only [αKnown]
    split_ifs with hxy
    · rfl
    · exact gf8_recover_slope (α i) (β i) (x i) (y i) hxy
  have hsum_α : αKnown + αTrueErased = α := by
    funext i
    dsimp only [Pi.add_apply, αTrueErased]
    rw [hknown_eq i]
    split_ifs <;> simp
  have hsupp_true : ∀ i, i ∉ coincidenceSet x y → αTrueErased i = 0 := by
    intro i hi
    simp only [coincidenceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [αTrueErased, hi]
  have hsyn_true : H.mulVec (Function.uncurry αTrueErased) =
      H.mulVec (Function.uncurry α) + H.mulVec (Function.uncurry αKnown) := by
    have hun : Function.uncurry αKnown + Function.uncurry αTrueErased = Function.uncurry α := by
      funext ⟨i, j⟩
      exact congrFun (congrFun hsum_α i) j
    have hmul : H.mulVec (Function.uncurry αKnown) + H.mulVec (Function.uncurry αTrueErased) =
        H.mulVec (Function.uncurry α) := by
      rw [← Matrix.mulVec_add, hun]
    funext r
    have hr := congrFun hmul r
    calc (H.mulVec (Function.uncurry αTrueErased)) r
        = (H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry αKnown) r) +
          H.mulVec (Function.uncurry αTrueErased) r := by rw [zmod2_add_self, zero_add]
      _ = H.mulVec (Function.uncurry αKnown) r +
          (H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry αTrueErased) r) := by
            rw [add_assoc]
      _ = H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry α) r := by
            rw [← Pi.add_apply, hr]
      _ = H.mulVec (Function.uncurry α) r + H.mulVec (Function.uncurry αKnown) r := add_comm _ _
  have hex : ∃ u : VecGF8 n, (∀ i, i ∉ coincidenceSet x y → u i = 0) ∧
      H.mulVec (Function.uncurry u) =
        H.mulVec (Function.uncurry α) + H.mulVec (Function.uncurry αKnown) :=
    ⟨αTrueErased, hsupp_true, hsyn_true⟩
  have hchoose_eq : Classical.choose hex = αTrueErased := by
    have hspec := Classical.choose_spec hex
    have hdiff_supp : ∀ i, i ∉ coincidenceSet x y → (Classical.choose hex + αTrueErased) i = 0 := by
      intro i hi
      simp [Pi.add_apply, hspec.1 i hi, hsupp_true i hi]
    have hdiff_ker : H.mulVec (Function.uncurry (Classical.choose hex + αTrueErased)) = 0 := by
      have hun : Function.uncurry (Classical.choose hex + αTrueErased) =
          Function.uncurry (Classical.choose hex) + Function.uncurry αTrueErased := by
        funext ⟨i, j⟩; rfl
      rw [hun, Matrix.mulVec_add, hspec.2, hsyn_true]
      funext r; exact zmod2_add_self _
    have h0 := hgood (Classical.choose hex + αTrueErased) hdiff_supp hdiff_ker
    funext i
    exact (gf8_eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)
  simp only [dite_eq_left_of_eq_true (eq_true hex), hchoose_eq, hsum_α]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  exact gf8_recover_intercept (α i) (β i) (x i)

noncomputable def fieldVanishingCode {n : ℕ} (H : SyndromeMatrix n) : NetworkCode n where
  M := fieldMsgType n
  instFinM := fieldMsgFin n
  instNeM := fieldMsgNe n
  Alp := fieldEdgeAlp n
  instFinAlp := fieldEdgeFin n
  cap_ok := card_fieldEdgeAlp_le n
  enc := fun e inp =>
    match e with
    | .sC_pA | .sC_pB | .sC_pU | .sC_pW | .sC_TX | .sC_TY | .sC_LC => inp
    | .sX_pA | .sX_pU | .sX_pV | .sX_pW | .sX_TY | .sX_TC => inp
    | .sY_pB | .sY_pU | .sY_pV | .sY_pW | .sY_TX | .sY_TC => inp
    | .sK_pW | .sK_TX | .sK_TY | .sK_TC => inp
    | .bnA =>
        let c := inp ⟨.sC_pA, rfl⟩
        let x := inp ⟨.sX_pA, rfl⟩
        (x, vecMul c.1 x + c.2, H.mulVec (Function.uncurry c.1))
    | .bnB =>
        let c := inp ⟨.sC_pB, rfl⟩
        let y := inp ⟨.sY_pB, rfl⟩
        (y, vecMul c.1 y + c.2)
    | .bnU =>
        let c := inp ⟨.sC_pU, rfl⟩
        let x := inp ⟨.sX_pU, rfl⟩
        let y := inp ⟨.sY_pU, rfl⟩
        c.1 + x + y
    | .bnV =>
        let x := inp ⟨.sX_pV, rfl⟩
        let y := inp ⟨.sY_pV, rfl⟩
        packPairs x y
    | .bnW =>
        let c := inp ⟨.sC_pW, rfl⟩
        let x := inp ⟨.sX_pW, rfl⟩
        let y := inp ⟨.sY_pW, rfl⟩
        let k := inp ⟨.sK_pW, rfl⟩
        (k.1 + (c.1 + x + y), k.2 + (c.2 + vecMul x y))
    | .qA_T | .qA_LA => inp ⟨.bnA, rfl⟩
    | .qB_T | .qB_LB => inp ⟨.bnB, rfl⟩
    | .qU_LA | .qU_LB => inp ⟨.bnU, rfl⟩
    | .qV_LC => inp ⟨.bnV, rfl⟩
    | .qW_TX | .qW_TY | .qW_TC | .qW_LA | .qW_LB | .qW_LC => inp ⟨.bnW, rfl⟩
  dec := fun t inp =>
    match t with
    | .T => decodeT_field H (inp ⟨.qA_T, rfl⟩) (inp ⟨.qB_T, rfl⟩)
    | .T_X =>
        let w := inp ⟨.qW_TX, rfl⟩
        let c := inp ⟨.sC_TX, rfl⟩
        let y := inp ⟨.sY_TX, rfl⟩
        let k := inp ⟨.sK_TX, rfl⟩
        (w.1 + k.1) + c.1 + y
    | .T_Y =>
        let w := inp ⟨.qW_TY, rfl⟩
        let c := inp ⟨.sC_TY, rfl⟩
        let x := inp ⟨.sX_TY, rfl⟩
        let k := inp ⟨.sK_TY, rfl⟩
        (w.1 + k.1) + c.1 + x
    | .T_C =>
        let w := inp ⟨.qW_TC, rfl⟩
        let x := inp ⟨.sX_TC, rfl⟩
        let y := inp ⟨.sY_TC, rfl⟩
        let k := inp ⟨.sK_TC, rfl⟩
        ((w.1 + k.1) + x + y, (w.2 + k.2) + vecMul x y)
    | .L_A =>
        let w := inp ⟨.qW_LA, rfl⟩
        let a := inp ⟨.qA_LA, rfl⟩
        let d := inp ⟨.qU_LA, rfl⟩
        let eRec := a.2.1 + vecMul a.1 a.1 + vecMul d a.1
        (w.1 + d, w.2 + eRec)
    | .L_B =>
        let w := inp ⟨.qW_LB, rfl⟩
        let b := inp ⟨.qB_LB, rfl⟩
        let d := inp ⟨.qU_LB, rfl⟩
        let eRec := b.2 + vecMul b.1 b.1 + vecMul d b.1
        (w.1 + d, w.2 + eRec)
    | .L_C =>
        let w := inp ⟨.qW_LC, rfl⟩
        let v := inp ⟨.qV_LC, rfl⟩
        let c := inp ⟨.sC_LC, rfl⟩
        let dRec := c.1 + unpackPairSum v
        let eRec := c.2 + unpackPairMul v
        (w.1 + dRec, w.2 + eRec)

lemma vecGF8_add_self {n : ℕ} (a : VecGF8 n) : a + a = 0 := by
  funext i; exact gf8_add_self (a i)

lemma fieldVanishingCode_six_exact {n : ℕ} (H : SyndromeMatrix n)
    (msg : ∀ s, (fieldVanishingCode H).M s) (t : Sink) (ht : t ≠ .T) :
    evalSink (fieldVanishingCode H) t msg = trueDemand msg t := by
  let c : VecGF8 n × VecGF8 n := msg .C
  let x : VecGF8 n := msg .X
  let y : VecGF8 n := msg .Y
  let k : VecGF8 n × VecGF8 n := msg .K
  cases t with
  | T => exact absurd rfl ht
  | T_X =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change k.1 + (c.1 + x + y) + k.1 + c.1 + y = x
      calc k.1 + (c.1 + x + y) + k.1 + c.1 + y
          = x + (k.1 + k.1) + (c.1 + c.1) + (y + y) := by abel
        _ = x := by simp [vecGF8_add_self]
  | T_Y =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change k.1 + (c.1 + x + y) + k.1 + c.1 + x = y
      calc k.1 + (c.1 + x + y) + k.1 + c.1 + x
          = y + (k.1 + k.1) + (c.1 + c.1) + (x + x) := by abel
        _ = y := by simp [vecGF8_add_self]
  | T_C =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change (k.1 + (c.1 + x + y) + k.1 + x + y, k.2 + (c.2 + vecMul x y) + k.2 + vecMul x y) = c
      refine Prod.ext ?_ ?_
      · calc k.1 + (c.1 + x + y) + k.1 + x + y
            = c.1 + (k.1 + k.1) + (x + x) + (y + y) := by abel
          _ = c.1 := by simp [vecGF8_add_self]
      · calc k.2 + (c.2 + vecMul x y) + k.2 + vecMul x y
            = c.2 + (k.2 + k.2) + (vecMul x y + vecMul x y) := by abel
          _ = c.2 := by simp [vecGF8_add_self]
  | L_A =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change (k.1 + (c.1 + x + y) + (c.1 + x + y),
              k.2 + (c.2 + vecMul x y) + ((vecMul c.1 x + c.2) + vecMul x x + vecMul (c.1 + x + y) x)) = k
      have heRec : (vecMul c.1 x + c.2) + vecMul x x + vecMul (c.1 + x + y) x =
          c.2 + vecMul x y := by
        funext i
        dsimp only [Pi.add_apply, vecMul]
        exact gf8_recover_e_from_point (c.1 i + x i + y i) (c.2 i + gf8Mul (x i) (y i))
          (x i) (gf8Mul (c.1 i) (x i) + c.2 i) (gf8_quad_at_x (c.1 i) (c.2 i) (x i) (y i))
      rw [heRec]
      refine Prod.ext ?_ ?_
      · calc k.1 + (c.1 + x + y) + (c.1 + x + y)
            = k.1 + ((c.1 + x + y) + (c.1 + x + y)) := by abel
          _ = k.1 := by rw [vecGF8_add_self, add_zero]
      · calc k.2 + (c.2 + vecMul x y) + (c.2 + vecMul x y)
            = k.2 + ((c.2 + vecMul x y) + (c.2 + vecMul x y)) := by abel
          _ = k.2 := by rw [vecGF8_add_self, add_zero]
  | L_B =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change (k.1 + (c.1 + x + y) + (c.1 + x + y),
              k.2 + (c.2 + vecMul x y) + ((vecMul c.1 y + c.2) + vecMul y y + vecMul (c.1 + x + y) y)) = k
      have heRec : (vecMul c.1 y + c.2) + vecMul y y + vecMul (c.1 + x + y) y =
          c.2 + vecMul x y := by
        funext i
        dsimp only [Pi.add_apply, vecMul]
        exact gf8_recover_e_from_point (c.1 i + x i + y i) (c.2 i + gf8Mul (x i) (y i))
          (y i) (gf8Mul (c.1 i) (y i) + c.2 i) (gf8_quad_at_y (c.1 i) (c.2 i) (x i) (y i))
      rw [heRec]
      refine Prod.ext ?_ ?_
      · calc k.1 + (c.1 + x + y) + (c.1 + x + y)
            = k.1 + ((c.1 + x + y) + (c.1 + x + y)) := by abel
          _ = k.1 := by rw [vecGF8_add_self, add_zero]
      · calc k.2 + (c.2 + vecMul x y) + (c.2 + vecMul x y)
            = k.2 + ((c.2 + vecMul x y) + (c.2 + vecMul x y)) := by abel
          _ = k.2 := by rw [vecGF8_add_self, add_zero]
  | L_C =>
      dsimp only [evalSink, evalEdge, evalBn, fieldVanishingCode, trueDemand]
      change (k.1 + (c.1 + x + y) + (c.1 + unpackPairSum (packPairs x y)),
              k.2 + (c.2 + vecMul x y) + (c.2 + unpackPairMul (packPairs x y))) = k
      rw [unpackPairSum_pack, unpackPairMul_pack]
      refine Prod.ext ?_ ?_
      · calc k.1 + (c.1 + x + y) + (c.1 + (x + y))
            = k.1 + ((c.1 + x + y) + (c.1 + x + y)) := by abel
          _ = k.1 := by rw [vecGF8_add_self, add_zero]
      · calc k.2 + (c.2 + vecMul x y) + (c.2 + vecMul x y)
            = k.2 + ((c.2 + vecMul x y) + (c.2 + vecMul x y)) := by abel
          _ = k.2 := by rw [vecGF8_add_self, add_zero]

lemma fieldVanishingCode_avgError_le {n : ℕ} (H : SyndromeMatrix n) :
    avgError (fieldVanishingCode H) ≤ syndromeFailFrac H := by
  classical
  let code := fieldVanishingCode H
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  have hsub : ∀ msg : ∀ s, code.M s, codeError code msg →
      ¬ syndromeGoodOn H (coincidenceSet (msg .X) (msg .Y)) := by
    intro msg ⟨t, ht⟩ hgood
    by_cases hT : t = .T
    · subst hT
      exact ht (decodeT_field_exact H (msg .C).1 (msg .C).2 (msg .X) (msg .Y) hgood)
    · exact ht (fieldVanishingCode_six_exact H msg t hT)
  -- Express avgError via msgEquivProd
  let eProd := msgEquivProd code.M
  have hnum_le : (Finset.univ.filter (codeError code)).card ≤
      Fintype.card (VecGF8 n × VecGF8 n) * Fintype.card (VecGF8 n × VecGF8 n) *
      (Finset.univ.filter (fun p : VecGF8 n × VecGF8 n =>
        ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card := by
    let badXY := Finset.univ.filter (fun p : VecGF8 n × VecGF8 n =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
    let S := (Finset.univ : Finset (VecGF8 n × VecGF8 n)) ×ˢ badXY ×ˢ
      (Finset.univ : Finset (VecGF8 n × VecGF8 n))
    let phi : (∀ s, code.M s) → (VecGF8 n × VecGF8 n) × (VecGF8 n × VecGF8 n) × (VecGF8 n × VecGF8 n) :=
      fun msg => (msg .C, (msg .X, msg .Y), msg .K)
    have hinj : Function.Injective phi := by
      intro m₁ m₂ h
      rcases Prod.mk.inj h with ⟨hC, hXYK⟩
      rcases Prod.mk.inj hXYK with ⟨hXY, hK⟩
      rcases Prod.mk.inj hXY with ⟨hX, hY⟩
      funext s; cases s
      · exact hC
      · exact hX
      · exact hY
      · exact hK
    have hmem : (Finset.univ.filter (codeError code)).image phi ⊆ S := by
      intro q hq
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨msg, herr, rfl⟩
      simp only [S, badXY, phi, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsub msg herr, Finset.mem_univ _⟩
    calc (Finset.univ.filter (codeError code)).card
        = ((Finset.univ.filter (codeError code)).image phi).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hmem
      _ = Fintype.card (VecGF8 n × VecGF8 n) *
          (badXY.card * Fintype.card (VecGF8 n × VecGF8 n)) := by
          simp [S, Finset.card_product]
      _ = Fintype.card (VecGF8 n × VecGF8 n) * Fintype.card (VecGF8 n × VecGF8 n) * badXY.card := by
          ring
  have hden : Fintype.card (∀ s, code.M s) =
      Fintype.card (VecGF8 n × VecGF8 n) * Fintype.card (VecGF8 n × VecGF8 n) *
      Fintype.card (VecGF8 n × VecGF8 n) := by
    rw [card_msg_prod code]
    have hC := card_fieldMsgType n .C
    have hX := card_fieldMsgType n .X
    change @Fintype.card (fieldMsgType n .C) (fieldMsgFin n .C) *
      @Fintype.card (fieldMsgType n .X) (fieldMsgFin n .X) *
      @Fintype.card (fieldMsgType n .Y) (fieldMsgFin n .Y) *
      @Fintype.card (fieldMsgType n .K) (fieldMsgFin n .K) = _
    rw [hC, hX]
    simp only [srcCap, ← pow_add]
    congr 1; ring
  unfold avgError syndromeFailFrac
  have hCKpos : (0 : ℝ) < (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) *
      (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) := by
    have : 0 < Fintype.card (VecGF8 n × VecGF8 n) := Fintype.card_pos
    positivity
  have hXYpos : (0 : ℝ) < (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := VecGF8 n × VecGF8 n)
  have hnumR : ((Finset.univ.filter (codeError (fieldVanishingCode H))).card : ℝ) ≤
      (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) * (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) *
      ((Finset.univ.filter (fun p : VecGF8 n × VecGF8 n =>
        ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) := by
    exact_mod_cast hnum_le
  have hdenR : (Fintype.card (∀ s, (fieldVanishingCode H).M s) : ℝ) =
      (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) * (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) *
      (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) := by
    exact_mod_cast hden
  have hEqNum : ((@Finset.filter _ (codeError (fieldVanishingCode H)) (Classical.decPred _) Finset.univ).card : ℝ) =
      ((Finset.univ.filter (codeError (fieldVanishingCode H))).card : ℝ) := by congr
  have hEqBad : ((@Finset.filter _ (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
        (Classical.decPred _) Finset.univ).card : ℝ) =
      ((Finset.univ.filter (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) := by
    congr
  rw [hEqNum, hEqBad, hdenR]
  rw [div_le_div_iff₀ (by positivity) hXYpos]
  nlinarith

theorem corner_vanishing_code_exists (n : ℕ) (hn : 0 < n) :
    ∃ code : NetworkCode n,
      (∀ s : Source, @Fintype.card (code.M s) (code.instFinM s) = 2 ^ (n * srcCap s)) ∧
      (∀ msg : ∀ s, code.M s, ∀ t : Sink, t ≠ .T → evalSink code t msg = trueDemand msg t) ∧
      avgError code ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := by
  obtain ⟨H, hH⟩ := lemSyndromeExistence_proof n hn
  refine ⟨fieldVanishingCode H, card_fieldMsgType n, fieldVanishingCode_six_exact H,
    le_trans (fieldVanishingCode_avgError_le H) hH⟩

/-! ## Subset-Restriction Averaging Lemma & Full Box $\mathcal{R}_{\mathrm{van}} = B_*$ -/

noncomputable def restrictNetworkCode {n : ℕ} (code : NetworkCode n)
    (S : ∀ s : Source, Finset (code.M s)) (hne : ∀ s, (S s).Nonempty) : NetworkCode n where
  M := fun s => {x : code.M s // x ∈ S s}
  instFinM := fun _s => inferInstance
  instNeM := fun s => ⟨⟨(hne s).choose, (hne s).choose_spec⟩⟩
  Alp := code.Alp
  instFinAlp := code.instFinAlp
  cap_ok := code.cap_ok
  enc := fun e inp =>
    match e with
    | .sC_pA => code.enc .sC_pA inp.1
    | .sX_pA => code.enc .sX_pA inp.1
    | .sC_pB => code.enc .sC_pB inp.1
    | .sY_pB => code.enc .sY_pB inp.1
    | .sC_pU => code.enc .sC_pU inp.1
    | .sX_pU => code.enc .sX_pU inp.1
    | .sY_pU => code.enc .sY_pU inp.1
    | .sX_pV => code.enc .sX_pV inp.1
    | .sY_pV => code.enc .sY_pV inp.1
    | .sC_pW => code.enc .sC_pW inp.1
    | .sX_pW => code.enc .sX_pW inp.1
    | .sY_pW => code.enc .sY_pW inp.1
    | .sK_pW => code.enc .sK_pW inp.1
    | .sC_TX => code.enc .sC_TX inp.1
    | .sY_TX => code.enc .sY_TX inp.1
    | .sK_TX => code.enc .sK_TX inp.1
    | .sC_TY => code.enc .sC_TY inp.1
    | .sX_TY => code.enc .sX_TY inp.1
    | .sK_TY => code.enc .sK_TY inp.1
    | .sX_TC => code.enc .sX_TC inp.1
    | .sY_TC => code.enc .sY_TC inp.1
    | .sK_TC => code.enc .sK_TC inp.1
    | .sC_LC => code.enc .sC_LC inp.1
    | .bnA => code.enc .bnA inp
    | .bnB => code.enc .bnB inp
    | .bnU => code.enc .bnU inp
    | .bnV => code.enc .bnV inp
    | .bnW => code.enc .bnW inp
    | .qA_T => code.enc .qA_T inp
    | .qB_T => code.enc .qB_T inp
    | .qW_TX => code.enc .qW_TX inp
    | .qW_TY => code.enc .qW_TY inp
    | .qW_TC => code.enc .qW_TC inp
    | .qW_LA => code.enc .qW_LA inp
    | .qA_LA => code.enc .qA_LA inp
    | .qU_LA => code.enc .qU_LA inp
    | .qW_LB => code.enc .qW_LB inp
    | .qB_LB => code.enc .qB_LB inp
    | .qU_LB => code.enc .qU_LB inp
    | .qW_LC => code.enc .qW_LC inp
    | .qV_LC => code.enc .qV_LC inp
  dec := fun t inp =>
    open Classical in
    let clamp (s : Source) (v : code.M s) : {x : code.M s // x ∈ S s} :=
      if hv : v ∈ S s then ⟨v, hv⟩ else ⟨(hne s).choose, (hne s).choose_spec⟩
    match t with
    | .T =>
        let r := code.dec .T inp
        (clamp .C r.1, clamp .X r.2.1, clamp .Y r.2.2)
    | .T_X => clamp .X (code.dec .T_X inp)
    | .T_Y => clamp .Y (code.dec .T_Y inp)
    | .T_C => clamp .C (code.dec .T_C inp)
    | .L_A => clamp .K (code.dec .L_A inp)
    | .L_B => clamp .K (code.dec .L_B inp)
    | .L_C => clamp .K (code.dec .L_C inp)

lemma evalEdge_restrict {n : ℕ} (code : NetworkCode n)
    (S : ∀ s : Source, Finset (code.M s)) (hne : ∀ s, (S s).Nonempty)
    (msg : ∀ s, {x : code.M s // x ∈ S s}) (e : Edge) :
    evalEdge (restrictNetworkCode code S hne) msg e =
      evalEdge code (fun s => (msg s).1) e := by
  cases e <;> rfl

lemma restrict_codeError_imp {n : ℕ} (code : NetworkCode n)
    (S : ∀ s : Source, Finset (code.M s)) (hne : ∀ s, (S s).Nonempty)
    (msg : ∀ s, {x : code.M s // x ∈ S s}) :
    codeError (restrictNetworkCode code S hne) msg → codeError code (fun s => (msg s).1) := by
  rintro ⟨t, ht⟩
  refine ⟨t, fun heq => ht ?_⟩
  have hinp : (fun e : InEdge (.sink t) => evalEdge (restrictNetworkCode code S hne) msg e.1) =
      (fun e : InEdge (.sink t) => evalEdge code (fun s => (msg s).1) e.1) := by
    funext e; exact evalEdge_restrict code S hne msg e.1
  unfold evalSink at ht heq ⊢
  rw [hinp]
  cases t
  · dsimp only [restrictNetworkCode, trueDemand] at heq ⊢
    rw [heq]
    simp [(msg .C).2, (msg .X).2, (msg .Y).2]
    rfl
  all_goals
    dsimp only [restrictNetworkCode, trueDemand] at heq ⊢
    rw [heq]
    simp [(msg _).2]
    rfl

lemma restrict_isZeroError {n : ℕ} (code : NetworkCode n) (hze : IsZeroError code)
    (S : ∀ s : Source, Finset (code.M s)) (hne : ∀ s, (S s).Nonempty) :
    IsZeroError (restrictNetworkCode code S hne) := by
  intro msg herr
  exact hze (fun s => (msg s).1) (restrict_codeError_imp code S hne msg herr)

lemma card_powersetCard_mem {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (hm : 1 ≤ m) (x : α) :
    ((Finset.powersetCard m (Finset.univ : Finset α)).filter (fun S => x ∈ S)).card =
      Nat.choose (Fintype.card α - 1) (m - 1) := by
  have hbij : ((Finset.powersetCard m (Finset.univ : Finset α)).filter (fun S => x ∈ S)).card =
      (Finset.powersetCard (m - 1) (Finset.univ.erase x)).card := by
    refine Finset.card_bij (fun S _ => S.erase x) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase x hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hxnot : x ∉ T := fun hx => (Finset.notMem_erase x Finset.univ) (hT.1 hx)
      refine ⟨insert x T, ?_, Finset.erase_insert hxnot⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hxnot, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

lemma exists_subset_restriction {n : ℕ} (code : NetworkCode n)
    (m : Source → ℕ) (hm_pos : ∀ s, 1 ≤ m s)
    (hm_le : ∀ s, m s ≤ @Fintype.card (code.M s) (code.instFinM s)) :
    ∃ code' : NetworkCode n,
      (∀ s, @Fintype.card (code'.M s) (code'.instFinM s) = m s) ∧
      avgError code' ≤ avgError code := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  let _ : ∀ s, Nonempty (code.M s) := code.instNeM
  let P (s : Source) : Finset (Finset (code.M s)) :=
    Finset.powersetCard (m s) Finset.univ
  have hPcard : ∀ s, (P s).card = Nat.choose (Fintype.card (code.M s)) (m s) := by
    intro s; simp [P, Finset.card_powersetCard]
  have hPpos : ∀ s, 0 < (P s).card := by
    intro s; rw [hPcard s]; exact Nat.choose_pos (hm_le s)
  let Fam : Finset (Finset (code.M .C) × Finset (code.M .X) × Finset (code.M .Y) × Finset (code.M .K)) :=
    P .C ×ˢ P .X ×ˢ P .Y ×ˢ P .K
  have hFam_ne : Fam.Nonempty := by
    refine Finset.Nonempty.product (Finset.card_pos.mp (hPpos .C))
      (Finset.Nonempty.product (Finset.card_pos.mp (hPpos .X))
        (Finset.Nonempty.product (Finset.card_pos.mp (hPpos .Y)) (Finset.card_pos.mp (hPpos .K))))
  let SOf (q : Finset (code.M .C) × Finset (code.M .X) × Finset (code.M .Y) × Finset (code.M .K)) :
      ∀ s, Finset (code.M s)
    | .C => q.1
    | .X => q.2.1
    | .Y => q.2.2.1
    | .K => q.2.2.2
  have hS_card : ∀ q ∈ Fam, ∀ s, (SOf q s).card = m s := by
    intro q hq s
    simp only [Fam, P, Finset.mem_product, Finset.mem_powersetCard] at hq
    cases s
    · exact hq.1.2
    · exact hq.2.1.2
    · exact hq.2.2.1.2
    · exact hq.2.2.2.2
  -- Count bad tuples inside SOf q summed over q ∈ Fam
  let badCount (q : Finset (code.M .C) × Finset (code.M .X) × Finset (code.M .Y) × Finset (code.M .K)) : ℕ :=
    (Finset.univ.filter (fun msg : ∀ s, code.M s =>
      (∀ s, msg s ∈ SOf q s) ∧ codeError code msg)).card
  have hsum_bad : ∑ q ∈ Fam, badCount q =
      (Nat.choose (Fintype.card (code.M .C) - 1) (m .C - 1) *
       Nat.choose (Fintype.card (code.M .X) - 1) (m .X - 1) *
       Nat.choose (Fintype.card (code.M .Y) - 1) (m .Y - 1) *
       Nat.choose (Fintype.card (code.M .K) - 1) (m .K - 1)) *
      (Finset.univ.filter (codeError code)).card := by
    simp only [badCount, Finset.card_filter]
    rw [Finset.sum_comm]
    have hterm : ∀ msg : ∀ s, code.M s,
        (∑ q ∈ Fam, if (∀ s, msg s ∈ SOf q s) ∧ codeError code msg then 1 else 0) =
          (if codeError code msg then
            Nat.choose (Fintype.card (code.M .C) - 1) (m .C - 1) *
            Nat.choose (Fintype.card (code.M .X) - 1) (m .X - 1) *
            Nat.choose (Fintype.card (code.M .Y) - 1) (m .Y - 1) *
            Nat.choose (Fintype.card (code.M .K) - 1) (m .K - 1)
          else 0) := by
      intro msg
      by_cases herr : codeError code msg
      · simp only [herr, and_true, ite_true]
        rw [← Finset.card_filter]
        have hEq : Fam.filter (fun q => ∀ s, msg s ∈ SOf q s) =
            (P .C).filter (fun S => msg .C ∈ S) ×ˢ
            (P .X).filter (fun S => msg .X ∈ S) ×ˢ
            (P .Y).filter (fun S => msg .Y ∈ S) ×ˢ
            (P .K).filter (fun S => msg .K ∈ S) := by
          ext ⟨sC, sX, sY, sK⟩
          simp only [Fam, SOf, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨h1, h2, h3, h4⟩, hall⟩
            exact ⟨⟨h1, hall .C⟩, ⟨h2, hall .X⟩, ⟨h3, hall .Y⟩, ⟨h4, hall .K⟩⟩
          · rintro ⟨⟨h1, m1⟩, ⟨h2, m2⟩, ⟨h3, m3⟩, ⟨h4, m4⟩⟩
            refine ⟨⟨h1, h2, h3, h4⟩, fun s => by cases s <;> assumption⟩
        rw [hEq, Finset.card_product, Finset.card_product, Finset.card_product]
        simp only [P, card_powersetCard_mem _ (hm_pos _)]
        ring
      · simp [herr]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_filter]
  -- Algebraic identity: N * C(N-1, m-1) = m * C(N, m)
  have hchoose_id : ∀ s : Source,
      Fintype.card (code.M s) * Nat.choose (Fintype.card (code.M s) - 1) (m s - 1) =
        m s * Nat.choose (Fintype.card (code.M s)) (m s) := by
    intro s
    have hN : 1 ≤ Fintype.card (code.M s) := le_trans (hm_pos s) (hm_le s)
    have h1 := Nat.add_one_mul_choose_eq (Fintype.card (code.M s) - 1) (m s - 1)
    have ha : Fintype.card (code.M s) - 1 + 1 = Fintype.card (code.M s) := Nat.sub_add_cancel hN
    have hb : m s - 1 + 1 = m s := Nat.sub_add_cancel (hm_pos s)
    rw [ha, hb] at h1
    linarith
  have hFam_card : Fam.card =
      Nat.choose (Fintype.card (code.M .C)) (m .C) *
      Nat.choose (Fintype.card (code.M .X)) (m .X) *
      Nat.choose (Fintype.card (code.M .Y)) (m .Y) *
      Nat.choose (Fintype.card (code.M .K)) (m .K) := by
    simp only [Fam, Finset.card_product, hPcard]; ring
  -- Pigeonhole: some q ∈ Fam has badCount q * Fintype.card (∀ s, code.M s) ≤ (mC*mX*mY*mK) * bad_total
  have hprod_id : Fintype.card (∀ s, code.M s) * ∑ q ∈ Fam, badCount q =
      Fam.card * ((m .C * m .X * m .Y * m .K) * (Finset.univ.filter (codeError code)).card) := by
    rw [hsum_bad, card_msg_prod code, hFam_card]
    have hC := hchoose_id .C
    have hX := hchoose_id .X
    have hY := hchoose_id .Y
    have hK := hchoose_id .K
    calc (Fintype.card (code.M .C) * Fintype.card (code.M .X) *
          Fintype.card (code.M .Y) * Fintype.card (code.M .K)) *
          ((Nat.choose (Fintype.card (code.M .C) - 1) (m .C - 1) *
            Nat.choose (Fintype.card (code.M .X) - 1) (m .X - 1) *
            Nat.choose (Fintype.card (code.M .Y) - 1) (m .Y - 1) *
            Nat.choose (Fintype.card (code.M .K) - 1) (m .K - 1)) *
            (Finset.univ.filter (codeError code)).card)
        = (Fintype.card (code.M .C) * Nat.choose (Fintype.card (code.M .C) - 1) (m .C - 1)) *
          (Fintype.card (code.M .X) * Nat.choose (Fintype.card (code.M .X) - 1) (m .X - 1)) *
          (Fintype.card (code.M .Y) * Nat.choose (Fintype.card (code.M .Y) - 1) (m .Y - 1)) *
          (Fintype.card (code.M .K) * Nat.choose (Fintype.card (code.M .K) - 1) (m .K - 1)) *
          (Finset.univ.filter (codeError code)).card := by ring
      _ = (m .C * Nat.choose (Fintype.card (code.M .C)) (m .C)) *
          (m .X * Nat.choose (Fintype.card (code.M .X)) (m .X)) *
          (m .Y * Nat.choose (Fintype.card (code.M .Y)) (m .Y)) *
          (m .K * Nat.choose (Fintype.card (code.M .K)) (m .K)) *
          (Finset.univ.filter (codeError code)).card := by rw [hC, hX, hY, hK]
      _ = _ := by ring
  obtain ⟨q₀, hq₀, hq₀_min⟩ := Fam.exists_min_image badCount hFam_ne
  have hmin_le : Fam.card * (Fintype.card (∀ s, code.M s) * badCount q₀) ≤
      Fam.card * ((m .C * m .X * m .Y * m .K) * (Finset.univ.filter (codeError code)).card) := by
    rw [← hprod_id]
    calc Fam.card * (Fintype.card (∀ s, code.M s) * badCount q₀)
        = Fintype.card (∀ s, code.M s) * (Fam.card * badCount q₀) := by ring
      _ ≤ Fintype.card (∀ s, code.M s) * ∑ q ∈ Fam, badCount q := by
          apply Nat.mul_le_mul_left
          have := Finset.sum_le_sum (fun q hq => hq₀_min q hq)
          simpa using this
  have hFam_pos : 0 < Fam.card := Finset.card_pos.mpr hFam_ne
  have hq₀_nat : Fintype.card (∀ s, code.M s) * badCount q₀ ≤
      (m .C * m .X * m .Y * m .K) * (Finset.univ.filter (codeError code)).card :=
    Nat.le_of_mul_le_mul_left hmin_le hFam_pos
  have hne : ∀ s, (SOf q₀ s).Nonempty := fun s =>
    Finset.card_pos.mp (by rw [hS_card q₀ hq₀ s]; exact hm_pos s)
  let code' := restrictNetworkCode code (SOf q₀) hne
  refine ⟨code', ?_, ?_⟩
  · intro s
    change Fintype.card {x : code.M s // x ∈ SOf q₀ s} = m s
    rw [Fintype.card_coe, hS_card q₀ hq₀ s]
  · let _ : ∀ s, Fintype (code'.M s) := code'.instFinM
    have hcard_code' : Fintype.card (∀ s, code'.M s) = m .C * m .X * m .Y * m .K := by
      rw [card_msg_prod code']
      simp only [code', restrictNetworkCode, Fintype.card_coe, hS_card q₀ hq₀]
    have herr_le : (Finset.univ.filter (codeError code')).card ≤ badCount q₀ := by
      let emb : (∀ s, code'.M s) → (∀ s, code.M s) := fun msg s => (msg s).1
      have hemb_inj : Function.Injective emb := by
        intro m₁ m₂ h; funext s; apply Subtype.ext; exact congrFun h s
      have hsub : (Finset.univ.filter (codeError code')).image emb ⊆
          Finset.univ.filter (fun msg : ∀ s, code.M s =>
            (∀ s, msg s ∈ SOf q₀ s) ∧ codeError code msg) := by
        intro msg hmsg
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
        rcases hmsg with ⟨m', hm', rfl⟩
        exact ⟨fun s => (m' s).2, restrict_codeError_imp code (SOf q₀) hne m' hm'⟩
      calc (Finset.univ.filter (codeError code')).card
          = ((Finset.univ.filter (codeError code')).image emb).card :=
            (Finset.card_image_of_injective _ hemb_inj).symm
        _ ≤ badCount q₀ := Finset.card_le_card hsub
    have hmul_nat : (Finset.univ.filter (codeError code')).card * Fintype.card (∀ s, code.M s) ≤
        (Finset.univ.filter (codeError code)).card * Fintype.card (∀ s, code'.M s) := by
      rw [hcard_code']
      calc (Finset.univ.filter (codeError code')).card * Fintype.card (∀ s, code.M s)
          ≤ badCount q₀ * Fintype.card (∀ s, code.M s) := Nat.mul_le_mul_right _ herr_le
        _ = Fintype.card (∀ s, code.M s) * badCount q₀ := mul_comm _ _
        _ ≤ (m .C * m .X * m .Y * m .K) * (Finset.univ.filter (codeError code)).card := hq₀_nat
        _ = (Finset.univ.filter (codeError code)).card * (m .C * m .X * m .Y * m .K) := mul_comm _ _
    unfold avgError
    have hp1 : (0 : ℝ) < Fintype.card (∀ s, code'.M s) := by
      rw [hcard_code']
      have hC := hm_pos .C; have hX := hm_pos .X; have hY := hm_pos .Y; have hK := hm_pos .K
      positivity
    have hp2 : (0 : ℝ) < Fintype.card (∀ s, code.M s) := by
      exact_mod_cast Fintype.card_pos (α := ∀ s, code.M s)
    rw [div_le_div_iff₀ hp1 hp2]
    exact_mod_cast hmul_nat

lemma boxB_subset_supportedVanishing : BoxB ⊆ {r | IsSupportedVanishingError r} := by
  intro r hr
  refine ⟨fun s => (hr s).1, fun k => k + 1, fun _ _ hab => Nat.add_lt_add_right hab 1,
    fun k => Nat.succ_pos k, ?_⟩
  have hex : ∀ k : ℕ, ∃ code : NetworkCode (k + 1),
      avgError code ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 27) ∧
      ∀ s : Source, r s - 1 / ((k + 1 : ℕ) : ℝ) ≤ codeRate (k + 1) code s := by
    intro k
    set n := k + 1
    have hn : 0 < n := by omega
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
    refine ⟨code', le_trans herr' hbase_err, fun s => ?_⟩
    unfold codeRate
    rw [Nat.cast_ofNat, hcard' s]
    have hlog : (n : ℝ) * r s - 1 ≤ Real.logb 2 (m s : ℝ) := by
      unfold m
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      linarith [Nat.lt_floor_add_one ((n : ℝ) * r s)]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hnR]
    have : (r s - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * r s - 1 := by
      field_simp [ne_of_gt hnR]
    linarith
  refine ⟨fun k => (hex k).choose, ?_, ?_⟩
  · -- avgError → 0 by squeeze with 2^(-(k+1)/27) → 0
    have hupper : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 27)) Filter.atTop (nhds 0) := by
      have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 27) := by positivity
      have hlt1 : (2 : ℝ) ^ (-(1 : ℝ) / 27) < 1 := by
        calc (2 : ℝ) ^ (-(1 : ℝ) / 27) < (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
          _ = 1 := Real.rpow_zero _
      have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hbase hlt1
      have hshift : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-(1 : ℝ) / 27)) ^ (k + 1)) Filter.atTop (nhds 0) :=
        hgeom.comp (Filter.tendsto_add_atTop_nat 1)
      refine hshift.congr (fun k => ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    exact squeeze_zero (fun k => avgError_nonneg _) (fun k => (hex k).choose_spec.1) hupper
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

theorem vanishingErrorRegion_eq_boxB : VanishingErrorRegion = BoxB :=
  le_antisymm vanishingErrorRegion_subset_boxB
    (subset_trans boxB_subset_supportedVanishing subset_closure)

theorem vanishingAchievability_proof : vanishingAchievabilityStmt :=
  ⟨corner_vanishing_code_exists, boxB_subset_supportedVanishing, vanishingErrorRegion_eq_boxB⟩

theorem obstructionControls_proof : obstructionControlsStmt :=
  ⟨obstruction_fiber_profile, syndromeFailFrac_pos⟩

end DirectedCoding.Network.VanishingCode
