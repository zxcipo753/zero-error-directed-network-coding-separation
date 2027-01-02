module

public import DirectedCoding.Network.GraphModel
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace DirectedCoding.Network.ZeroErrorConverse

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate
open DirectedCoding.Network.GraphModel

/-!
# Section 3: Universal Finite Counting Bound for All Zero-Error Codes (Lemma 2)
-/

/-! ## Elementary 3-Sequence Hölder Inequality in `ℕ` -/

lemma amgm3_real {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  have h : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

lemma holder3_nat {ι : Type} [Fintype ι] (K : ℕ) (m a b c : ι → ℕ)
    (h : ∀ i, m i ^ 3 ≤ K * a i * b i * c i) :
    (∑ i, m i) ^ 3 ≤ K * (∑ i, a i) * (∑ i, b i) * (∑ i, c i) := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  set C := ∑ i, c i
  by_cases h0 : K = 0 ∨ A = 0 ∨ B = 0 ∨ C = 0
  · have hm0 : ∀ i, m i = 0 := by
      intro i
      have hi := h i
      rcases h0 with rfl | hA | hB | hC
      · simp at hi; exact hi
      · have : a i = 0 := Nat.eq_zero_of_le_zero (by rw [← hA]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp [this] at hi; exact hi
      · have : b i = 0 := Nat.eq_zero_of_le_zero (by rw [← hB]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp [this] at hi; exact hi
      · have : c i = 0 := Nat.eq_zero_of_le_zero (by rw [← hC]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp [this] at hi; exact hi
    simp [hm0]
  · push Not at h0
    rcases h0 with ⟨hK, hA, hB, hC⟩
    have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hAR : (0 : ℝ) < A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
    have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    have hCR : (0 : ℝ) < C := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    set R : ℝ := ((K : ℝ) * (A : ℝ) * (B : ℝ) * (C : ℝ)) ^ ((1 : ℝ) / 3)
    have hRpos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    have hRcube : R ^ 3 = (K : ℝ) * (A : ℝ) * (B : ℝ) * (C : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hterm : ∀ i : ι, (m i : ℝ) / R ≤ ((a i : ℝ) / A + (b i : ℝ) / B + (c i : ℝ) / C) / 3 := by
      intro i
      set x : ℝ := ((a i : ℝ) / A) ^ ((1 : ℝ) / 3)
      set y : ℝ := ((b i : ℝ) / B) ^ ((1 : ℝ) / 3)
      set z : ℝ := ((c i : ℝ) / C) ^ ((1 : ℝ) / 3)
      have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
      have hy : 0 ≤ y := Real.rpow_nonneg (by positivity) _
      have hz : 0 ≤ z := Real.rpow_nonneg (by positivity) _
      have hxc : x ^ 3 = (a i : ℝ) / A := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hyc : y ^ 3 = (b i : ℝ) / B := by
        dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hzc : z ^ 3 = (c i : ℝ) / C := by
        dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hcube : ((m i : ℝ) / R) ^ 3 ≤ (x * y * z) ^ 3 := by
        rw [div_pow, hRcube, mul_pow, mul_pow, hxc, hyc, hzc]
        have hiR : (m i : ℝ) ^ 3 ≤ (K : ℝ) * (a i : ℝ) * (b i : ℝ) * (c i : ℝ) := by
          exact_mod_cast h i
        rw [div_le_iff₀ (by positivity)]
        have hrhs : (a i : ℝ) / A * ((b i : ℝ) / B) * ((c i : ℝ) / C) *
            ((K : ℝ) * A * B * C) = (K : ℝ) * (a i : ℝ) * (b i : ℝ) * (c i : ℝ) := by
          field_simp [ne_of_gt hAR, ne_of_gt hBR, ne_of_gt hCR]
        linarith
      have hle_xyz : (m i : ℝ) / R ≤ x * y * z := by
        by_contra hlt
        push Not at hlt
        have h1 : (x * y * z) ^ 3 < ((m i : ℝ) / R) ^ 3 := by
          have hxy : 0 ≤ x * y * z := by positivity
          exact pow_lt_pow_left₀ hlt hxy (by norm_num)
        linarith
      have ham := amgm3_real hx hy hz
      rw [hxc, hyc, hzc] at ham
      linarith
    have hsum_le : (∑ i : ι, (m i : ℝ)) / R ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ i : ι, (m i : ℝ) / R
          ≤ ∑ i : ι, ((a i : ℝ) / A + (b i : ℝ) / B + (c i : ℝ) / C) / 3 :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = ((∑ i : ι, (a i : ℝ)) / A + (∑ i : ι, (b i : ℝ)) / B + (∑ i : ι, (c i : ℝ)) / C) / 3 := by
            simp only [← Finset.sum_div, Finset.sum_add_distrib]
        _ = (A / A + B / B + C / C) / 3 := by
            simp only [A, B, C, Nat.cast_sum]
        _ = 1 := by
            rw [div_self (ne_of_gt hAR), div_self (ne_of_gt hBR), div_self (ne_of_gt hCR)]
            norm_num
    have hsum_le_R : (∑ i : ι, (m i : ℝ)) ≤ R := by
      rwa [div_le_one hRpos] at hsum_le
    have hreal : (∑ i : ι, (m i : ℝ)) ^ 3 ≤ (K : ℝ) * (A : ℝ) * (B : ℝ) * (C : ℝ) := by
      calc (∑ i : ι, (m i : ℝ)) ^ 3
          ≤ R ^ 3 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hsum_le_R 3
        _ = (K : ℝ) * (A : ℝ) * (B : ℝ) * (C : ℝ) := hRcube
    exact_mod_cast hreal

lemma nat_sq_sum_le_card_mul_sum_sq {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ x ∈ s, 2 * (f x : ℤ) = 2 * ∑ x ∈ s, (f x : ℤ) := (Finset.mul_sum ..).symm
    rw [h2]
    ring
  have hZ : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hZ

lemma sum_cube_le_of_uniform {α : Type} (s : Finset α) (f : α → ℕ) (R : ℕ)
    (hf : ∀ x ∈ s, f x ^ 3 ≤ R) :
    (∑ x ∈ s, f x) ^ 3 ≤ s.card ^ 3 * R := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image f hne
    have hle : ∑ x ∈ s, f x ≤ s.card * f x₀ := by
      calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, f x₀ := Finset.sum_le_sum (fun x hx => hmax x hx)
        _ = s.card * f x₀ := by simp
    calc (∑ x ∈ s, f x) ^ 3
        ≤ (s.card * f x₀) ^ 3 := Nat.pow_le_pow_left hle 3
      _ = s.card ^ 3 * f x₀ ^ 3 := mul_pow _ _ _
      _ ≤ s.card ^ 3 * R := Nat.mul_le_mul_left _ (hf x₀ hx₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-! ## Extracting Effective Bottleneck Maps & Decoding Injectivities -/

section FixedZeroErrorCode

variable {n : ℕ} (code : NetworkCode n)

def effA (c : code.M .C) (x : code.M .X) : code.Alp .bnA :=
  code.enc .bnA (fun ⟨e, he⟩ =>
    match e, he with
    | .sC_pA, _ => code.enc .sC_pA c
    | .sX_pA, _ => code.enc .sX_pA x)

def effB (c : code.M .C) (y : code.M .Y) : code.Alp .bnB :=
  code.enc .bnB (fun ⟨e, he⟩ =>
    match e, he with
    | .sC_pB, _ => code.enc .sC_pB c
    | .sY_pB, _ => code.enc .sY_pB y)

def effU (c : code.M .C) (x : code.M .X) (y : code.M .Y) : code.Alp .bnU :=
  code.enc .bnU (fun ⟨e, he⟩ =>
    match e, he with
    | .sC_pU, _ => code.enc .sC_pU c
    | .sX_pU, _ => code.enc .sX_pU x
    | .sY_pU, _ => code.enc .sY_pU y)

def effV (x : code.M .X) (y : code.M .Y) : code.Alp .bnV :=
  code.enc .bnV (fun ⟨e, he⟩ =>
    match e, he with
    | .sX_pV, _ => code.enc .sX_pV x
    | .sY_pV, _ => code.enc .sY_pV y)

def effW (c : code.M .C) (x : code.M .X) (y : code.M .Y) (k : code.M .K) : code.Alp .bnW :=
  code.enc .bnW (fun ⟨e, he⟩ =>
    match e, he with
    | .sC_pW, _ => code.enc .sC_pW c
    | .sX_pW, _ => code.enc .sX_pW x
    | .sY_pW, _ => code.enc .sY_pW y
    | .sK_pW, _ => code.enc .sK_pW k)

lemma evalBn_A_eq (c x y k) : evalBn code (mkMsg c x y k) .A = effA code c x := rfl
lemma evalBn_B_eq (c x y k) : evalBn code (mkMsg c x y k) .B = effB code c y := rfl
lemma evalBn_U_eq (c x y k) : evalBn code (mkMsg c x y k) .U = effU code c x y := rfl
lemma evalBn_V_eq (c x y k) : evalBn code (mkMsg c x y k) .V = effV code x y := rfl
lemma evalBn_W_eq (c x y k) : evalBn code (mkMsg c x y k) .W = effW code c x y k := rfl

lemma zeroError_sink {hze : IsZeroError code} (t : Sink) (msg : ∀ s, code.M s) :
    evalSink code t msg = trueDemand msg t := by
  by_contra hne
  exact hze msg ⟨t, hne⟩

lemma T_inj (hze : IsZeroError code) {c₁ c₂ x₁ x₂ y₁ y₂}
    (hA : effA code c₁ x₁ = effA code c₂ x₂)
    (hB : effB code c₁ y₁ = effB code c₂ y₂) :
    c₁ = c₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨k₀⟩ := code.instNeM .K
  have h1 := zeroError_sink code (hze := hze) .T (mkMsg c₁ x₁ y₁ k₀)
  have h2 := zeroError_sink code (hze := hze) .T (mkMsg c₂ x₂ y₂ k₀)
  have heq : evalSink code .T (mkMsg c₁ x₁ y₁ k₀) = evalSink code .T (mkMsg c₂ x₂ y₂ k₀) := by
    dsimp only [evalSink]
    congr 1
    funext ⟨e, he⟩
    cases e <;> cases he
    · dsimp only [evalEdge]
      congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hA
    · dsimp only [evalEdge]
      congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hB
  rw [h1, h2] at heq
  dsimp only [trueDemand, mkMsg] at heq
  rcases Prod.mk.inj heq with ⟨hc, hxy⟩
  rcases Prod.mk.inj hxy with ⟨hx, hy⟩
  exact ⟨hc, hx, hy⟩

lemma effA_inj_x (hze : IsZeroError code) (c : code.M .C) :
    Function.Injective (effA code c) := by
  intro x₁ x₂ h
  obtain ⟨y₀⟩ := code.instNeM .Y
  exact (T_inj code hze h rfl (y₁ := y₀) (y₂ := y₀)).2.1

lemma effB_inj_y (hze : IsZeroError code) (c : code.M .C) :
    Function.Injective (effB code c) := by
  intro y₁ y₂ h
  obtain ⟨x₀⟩ := code.instNeM .X
  exact (T_inj code hze rfl h (x₁ := x₀) (x₂ := x₀)).2.2

lemma TX_inj (hze : IsZeroError code) {c x₁ x₂ y k}
    (hW : effW code c x₁ y k = effW code c x₂ y k) : x₁ = x₂ := by
  have h1 := zeroError_sink code (hze := hze) .T_X (mkMsg c x₁ y k)
  have h2 := zeroError_sink code (hze := hze) .T_X (mkMsg c x₂ y k)
  have heq : evalSink code .T_X (mkMsg c x₁ y k) = evalSink code .T_X (mkMsg c x₂ y k) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · rfl
    · rfl
    · rfl
  rw [h1, h2] at heq
  exact heq

lemma TY_inj (hze : IsZeroError code) {c x y₁ y₂ k}
    (hW : effW code c x y₁ k = effW code c x y₂ k) : y₁ = y₂ := by
  have h1 := zeroError_sink code (hze := hze) .T_Y (mkMsg c x y₁ k)
  have h2 := zeroError_sink code (hze := hze) .T_Y (mkMsg c x y₂ k)
  have heq : evalSink code .T_Y (mkMsg c x y₁ k) = evalSink code .T_Y (mkMsg c x y₂ k) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · rfl
    · rfl
    · rfl
  rw [h1, h2] at heq
  exact heq

lemma TC_inj (hze : IsZeroError code) {c₁ c₂ x y k}
    (hW : effW code c₁ x y k = effW code c₂ x y k) : c₁ = c₂ := by
  have h1 := zeroError_sink code (hze := hze) .T_C (mkMsg c₁ x y k)
  have h2 := zeroError_sink code (hze := hze) .T_C (mkMsg c₂ x y k)
  have heq : evalSink code .T_C (mkMsg c₁ x y k) = evalSink code .T_C (mkMsg c₂ x y k) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · rfl
    · rfl
    · rfl
  rw [h1, h2] at heq
  exact heq

lemma LA_inj (hze : IsZeroError code) {c₁ c₂ x₁ x₂ y₁ y₂ k₁ k₂}
    (hW : effW code c₁ x₁ y₁ k₁ = effW code c₂ x₂ y₂ k₂)
    (hA : effA code c₁ x₁ = effA code c₂ x₂)
    (hU : effU code c₁ x₁ y₁ = effU code c₂ x₂ y₂) : k₁ = k₂ := by
  have h1 := zeroError_sink code (hze := hze) .L_A (mkMsg c₁ x₁ y₁ k₁)
  have h2 := zeroError_sink code (hze := hze) .L_A (mkMsg c₂ x₂ y₂ k₂)
  have heq : evalSink code .L_A (mkMsg c₁ x₁ y₁ k₁) = evalSink code .L_A (mkMsg c₂ x₂ y₂ k₂) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hA
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hU
  rw [h1, h2] at heq
  exact heq

lemma LB_inj (hze : IsZeroError code) {c₁ c₂ x₁ x₂ y₁ y₂ k₁ k₂}
    (hW : effW code c₁ x₁ y₁ k₁ = effW code c₂ x₂ y₂ k₂)
    (hB : effB code c₁ y₁ = effB code c₂ y₂)
    (hU : effU code c₁ x₁ y₁ = effU code c₂ x₂ y₂) : k₁ = k₂ := by
  have h1 := zeroError_sink code (hze := hze) .L_B (mkMsg c₁ x₁ y₁ k₁)
  have h2 := zeroError_sink code (hze := hze) .L_B (mkMsg c₂ x₂ y₂ k₂)
  have heq : evalSink code .L_B (mkMsg c₁ x₁ y₁ k₁) = evalSink code .L_B (mkMsg c₂ x₂ y₂ k₂) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hB
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hU
  rw [h1, h2] at heq
  exact heq

lemma LC_inj (hze : IsZeroError code) {c₁ c₂ x₁ x₂ y₁ y₂ k₁ k₂}
    (hW : effW code c₁ x₁ y₁ k₁ = effW code c₂ x₂ y₂ k₂)
    (hC : c₁ = c₂)
    (hV : effV code x₁ y₁ = effV code x₂ y₂) : k₁ = k₂ := by
  subst hC
  have h1 := zeroError_sink code (hze := hze) .L_C (mkMsg c₁ x₁ y₁ k₁)
  have h2 := zeroError_sink code (hze := hze) .L_C (mkMsg c₁ x₂ y₂ k₂)
  have heq : evalSink code .L_C (mkMsg c₁ x₁ y₁ k₁) = evalSink code .L_C (mkMsg c₁ x₂ y₂ k₂) := by
    dsimp only [evalSink]
    congr 1; funext ⟨e, he⟩; cases e <;> cases he
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hW
    · dsimp only [evalEdge]; congr 1; funext ⟨e', he'⟩; cases e' <;> cases he'; exact hV
    · rfl
  rw [h1, h2] at heq
  exact heq

/-! ## Proof of Lemma 2 (Finite Counting Inequality) -/

theorem lem_counting_converse (hze : IsZeroError code) :
    (@Fintype.card (code.M .C) (code.instFinM .C)) ^ 2 *
    (@Fintype.card (code.M .X) (code.instFinM .X)) ^ 2 *
    (@Fintype.card (code.M .Y) (code.instFinM .Y)) ^ 2 *
    (@Fintype.card (code.M .K) (code.instFinM .K)) ^ 3 ≤
      bnImageCard code .A * bnImageCard code .B *
      (bnImageCard code .U) ^ 2 * bnImageCard code .V *
      (bnImageCard code .W) ^ 3 := by
  classical
  let _ : ∀ s, Fintype (code.M s) := code.instFinM
  let _ : ∀ s, Nonempty (code.M s) := code.instNeM
  let _ : ∀ e, Fintype (code.Alp e) := code.instFinAlp
  let NC := Fintype.card (code.M .C)
  let NX := Fintype.card (code.M .X)
  let NY := Fintype.card (code.M .Y)
  let NK := Fintype.card (code.M .K)
  let imgE (E : Bottleneck) : Finset (code.Alp (bnEdge E)) :=
    Finset.univ.image (fun msg : ∀ s, code.M s => evalBn code msg E)
  have himg_card : ∀ E, (imgE E).card = bnImageCard code E := fun E => by
    unfold bnImageCard; congr
  let S (k : code.M .K) (w : code.Alp .bnW) : Finset (code.M .C × code.M .X × code.M .Y) :=
    Finset.univ.filter (fun p => effW code p.1 p.2.1 p.2.2 k = w)
  let Aset (k : code.M .K) (w : code.Alp .bnW) : Finset (code.Alp .bnA) :=
    (S k w).image (fun p => effA code p.1 p.2.1)
  let Bset (k : code.M .K) (w : code.Alp .bnW) : Finset (code.Alp .bnB) :=
    (S k w).image (fun p => effB code p.1 p.2.2)
  let Cset (k : code.M .K) (w : code.Alp .bnW) : Finset (code.M .C) :=
    (S k w).image Prod.fst
  -- Step 1: Fiber bound (3): (S k w).card ^ 3 ≤ NX * NY * a * b * c
  have hfiber : ∀ k w, (S k w).card ^ 3 ≤
      NX * NY * (Aset k w).card * (Bset k w).card * (Cset k w).card := by
    intro k w
    let Sc (c : code.M .C) := (S k w).filter (fun p => p.1 = c)
    let ScA (c : code.M .C) := (Sc c).image (fun p => effA code p.1 p.2.1)
    let ScB (c : code.M .C) := (Sc c).image (fun p => effB code p.1 p.2.2)
    have hScA_card : ∀ c, (ScA c).card = (Sc c).card := by
      intro c
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sc, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases p₁ with ⟨c₁, x₁, y₁⟩; rcases p₂ with ⟨c₂, x₂, y₂⟩
      dsimp only at hp₁ hp₂ heq
      rcases hp₁ with ⟨hp₁w, hc₁⟩; rcases hp₂ with ⟨hp₂w, hc₂⟩
      rw [hc₁] at hp₁w heq; rw [hc₂] at hp₂w heq
      have hx : x₁ = x₂ := effA_inj_x code hze c heq
      subst hx
      have hy : y₁ = y₂ := TY_inj code hze (hp₁w.trans hp₂w.symm)
      subst hy; rw [hc₁, hc₂]
    have hScB_card : ∀ c, (ScB c).card = (Sc c).card := by
      intro c
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sc, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases p₁ with ⟨c₁, x₁, y₁⟩; rcases p₂ with ⟨c₂, x₂, y₂⟩
      dsimp only at hp₁ hp₂ heq
      rcases hp₁ with ⟨hp₁w, hc₁⟩; rcases hp₂ with ⟨hp₂w, hc₂⟩
      rw [hc₁] at hp₁w heq; rw [hc₂] at hp₂w heq
      have hy : y₁ = y₂ := effB_inj_y code hze c heq
      subst hy
      have hx : x₁ = x₂ := TX_inj code hze (hp₁w.trans hp₂w.symm)
      subst hx; rw [hc₁, hc₂]
    have hdisj : Set.PairwiseDisjoint (Cset k w : Set (code.M .C)) (fun c => ScA c ×ˢ ScB c) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases ab with ⟨a, b⟩
      simp only [Finset.mem_product, ScA, ScB, Sc, Finset.mem_image, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨⟨p₁, ⟨_, rfl⟩, ha₁⟩, ⟨q₁, ⟨_, hc₁⟩, hb₁⟩⟩
      rcases h2 with ⟨⟨p₂, ⟨_, rfl⟩, ha₂⟩, ⟨q₂, ⟨_, hc₂⟩, hb₂⟩⟩
      rw [hc₁] at hb₁; rw [hc₂] at hb₂
      have hc : p₁.1 = p₂.1 := (T_inj code hze (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)).1
      exact hne hc
    have hsub : (Cset k w).biUnion (fun c => ScA c ×ˢ ScB c) ⊆ Aset k w ×ˢ Bset k w := by
      intro ab hab
      simp only [Finset.mem_biUnion, Finset.mem_product, ScA, ScB, Sc, Aset, Bset,
        Finset.mem_image, Finset.mem_filter] at hab ⊢
      rcases hab with ⟨c, _, ⟨p, ⟨hpS, _⟩, hpA⟩, ⟨q, ⟨hqS, _⟩, hqB⟩⟩
      exact ⟨⟨p, hpS, hpA⟩, ⟨q, hqS, hqB⟩⟩
    have hsum_sq : ∑ c ∈ Cset k w, (Sc c).card ^ 2 ≤ (Aset k w).card * (Bset k w).card := by
      calc ∑ c ∈ Cset k w, (Sc c).card ^ 2
          = ∑ c ∈ Cset k w, (ScA c ×ˢ ScB c).card := by
              refine Finset.sum_congr rfl (fun c _ => ?_)
              rw [Finset.card_product, hScA_card c, hScB_card c, sq]
        _ = ((Cset k w).biUnion (fun c => ScA c ×ˢ ScB c)).card :=
              (Finset.card_biUnion hdisj).symm
        _ ≤ (Aset k w ×ˢ Bset k w).card := Finset.card_le_card hsub
        _ = (Aset k w).card * (Bset k w).card := Finset.card_product _ _
    have hsum_t : ∑ c ∈ Cset k w, (Sc c).card = (S k w).card := by
      have := Finset.card_eq_sum_card_fiberwise (s := S k w) (t := Cset k w) (f := Prod.fst)
        (fun p hp => Finset.mem_image_of_mem _ hp)
      exact this.symm
    have hCS : (S k w).card ^ 2 ≤ (Cset k w).card * (Aset k w).card * (Bset k w).card := by
      calc (S k w).card ^ 2
          = (∑ c ∈ Cset k w, (Sc c).card) ^ 2 := by rw [hsum_t]
        _ ≤ (Cset k w).card * ∑ c ∈ Cset k w, (Sc c).card ^ 2 :=
            nat_sq_sum_le_card_mul_sum_sq _ _
        _ ≤ (Cset k w).card * ((Aset k w).card * (Bset k w).card) :=
            Nat.mul_le_mul_left _ hsum_sq
        _ = (Cset k w).card * (Aset k w).card * (Bset k w).card := by ring
    have hm_le : (S k w).card ≤ NX * NY := by
      have hinj : Set.InjOn (fun p : code.M .C × code.M .X × code.M .Y => p.2) (S k w : Set _) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        rcases p₁ with ⟨c₁, x₁, y₁⟩; rcases p₂ with ⟨c₂, x₂, y₂⟩
        dsimp only at hp₁ hp₂ heq
        cases heq
        have hc : c₁ = c₂ := TC_inj code hze (hp₁.trans hp₂.symm)
        subst hc; rfl
      calc (S k w).card
          = ((S k w).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = NX * NY := by simp [NX, NY, Fintype.card_prod]
    calc (S k w).card ^ 3
        = (S k w).card * (S k w).card ^ 2 := by ring
      _ ≤ (NX * NY) * ((Cset k w).card * (Aset k w).card * (Bset k w).card) :=
          Nat.mul_le_mul hm_le hCS
      _ = NX * NY * (Aset k w).card * (Bset k w).card * (Cset k w).card := by ring
  -- Step 2: Key packing bounds (4) at fixed w
  have hpackA : ∀ w, ∑ k : code.M .K, (Aset k w).card ≤ bnImageCard code .A * bnImageCard code .U := by
    intro w
    let P (k : code.M .K) : Finset (code.Alp .bnA × code.Alp .bnU) :=
      (S k w).image (fun p => (effA code p.1 p.2.1, effU code p.1 p.2.1 p.2.2))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (code.M .K)) P := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro au h1 h2
      simp only [P, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨⟨c₁, x₁, y₁⟩, hw₁, hau₁⟩
      rcases h2 with ⟨⟨c₂, x₂, y₂⟩, hw₂, hau₂⟩
      have hpair := hau₁.trans hau₂.symm
      rw [Prod.mk.injEq] at hpair
      exact hne (LA_inj code hze (hw₁.trans hw₂.symm) hpair.1 hpair.2)
    have hsub : Finset.univ.biUnion P ⊆ imgE .A ×ˢ imgE .U := by
      intro au hau
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, S,
        Finset.mem_image, Finset.mem_filter] at hau
      rcases hau with ⟨k, ⟨c, x, y⟩, _, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨mkMsg c x y k, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨mkMsg c x y k, Finset.mem_univ _, rfl⟩⟩
    calc ∑ k : code.M .K, (Aset k w).card
        ≤ ∑ k : code.M .K, (P k).card := by
          apply Finset.sum_le_sum; intro k _
          have hsubA : Aset k w = (P k).image Prod.fst := by
            ext a; simp [Aset, P]
          rw [hsubA]; exact Finset.card_image_le
      _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (imgE .A ×ˢ imgE .U).card := Finset.card_le_card hsub
      _ = bnImageCard code .A * bnImageCard code .U := by
          rw [Finset.card_product, himg_card .A, himg_card .U]
  have hpackB : ∀ w, ∑ k : code.M .K, (Bset k w).card ≤ bnImageCard code .B * bnImageCard code .U := by
    intro w
    let P (k : code.M .K) : Finset (code.Alp .bnB × code.Alp .bnU) :=
      (S k w).image (fun p => (effB code p.1 p.2.2, effU code p.1 p.2.1 p.2.2))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (code.M .K)) P := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro bu h1 h2
      simp only [P, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨⟨c₁, x₁, y₁⟩, hw₁, hbu₁⟩
      rcases h2 with ⟨⟨c₂, x₂, y₂⟩, hw₂, hbu₂⟩
      have hpair := hbu₁.trans hbu₂.symm
      rw [Prod.mk.injEq] at hpair
      exact hne (LB_inj code hze (hw₁.trans hw₂.symm) hpair.1 hpair.2)
    have hsub : Finset.univ.biUnion P ⊆ imgE .B ×ˢ imgE .U := by
      intro bu hbu
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, S,
        Finset.mem_image, Finset.mem_filter] at hbu
      rcases hbu with ⟨k, ⟨c, x, y⟩, _, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨mkMsg c x y k, Finset.mem_univ _, rfl⟩,
         Finset.mem_image.mpr ⟨mkMsg c x y k, Finset.mem_univ _, rfl⟩⟩
    calc ∑ k : code.M .K, (Bset k w).card
        ≤ ∑ k : code.M .K, (P k).card := by
          apply Finset.sum_le_sum; intro k _
          have hsubB : Bset k w = (P k).image Prod.fst := by
            ext b; simp [Bset, P]
          rw [hsubB]; exact Finset.card_image_le
      _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (imgE .B ×ˢ imgE .U).card := Finset.card_le_card hsub
      _ = bnImageCard code .B * bnImageCard code .U := by
          rw [Finset.card_product, himg_card .B, himg_card .U]
  have hpackC : ∀ w, ∑ k : code.M .K, (Cset k w).card ≤ NC * bnImageCard code .V := by
    intro w
    let P (k : code.M .K) : Finset (code.M .C × code.Alp .bnV) :=
      (S k w).image (fun p => (p.1, effV code p.2.1 p.2.2))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (code.M .K)) P := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro cv h1 h2
      simp only [P, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨⟨c₁, x₁, y₁⟩, hw₁, hcv₁⟩
      rcases h2 with ⟨⟨c₂, x₂, y₂⟩, hw₂, hcv₂⟩
      have hpair := hcv₁.trans hcv₂.symm
      rw [Prod.mk.injEq] at hpair
      exact hne (LC_inj code hze (hw₁.trans hw₂.symm) hpair.1 hpair.2)
    have hsub : Finset.univ.biUnion P ⊆ Finset.univ ×ˢ imgE .V := by
      intro cv hcv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, S,
        Finset.mem_image, Finset.mem_filter] at hcv
      rcases hcv with ⟨k, ⟨c, x, y⟩, _, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨mkMsg c x y k, Finset.mem_univ _, rfl⟩⟩
    calc ∑ k : code.M .K, (Cset k w).card
        ≤ ∑ k : code.M .K, (P k).card := by
          apply Finset.sum_le_sum; intro k _
          have hsubC : Cset k w = (P k).image Prod.fst := by
            ext c; simp [Cset, P]
          rw [hsubC]; exact Finset.card_image_le
      _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ ×ˢ imgE .V).card := Finset.card_le_card hsub
      _ = NC * bnImageCard code .V := by
          rw [Finset.card_product, Finset.card_univ, himg_card .V]
  -- Step 3: Apply 3-sequence Hölder over k at each w
  let R := NX * NY * (bnImageCard code .A * bnImageCard code .U) *
    (bnImageCard code .B * bnImageCard code .U) * (NC * bnImageCard code .V)
  have hsum_k : ∀ w, (∑ k : code.M .K, (S k w).card) ^ 3 ≤ R := by
    intro w
    have hH := holder3_nat (NX * NY) (fun k => (S k w).card)
      (fun k => (Aset k w).card) (fun k => (Bset k w).card) (fun k => (Cset k w).card)
      (fun k => hfiber k w)
    calc (∑ k : code.M .K, (S k w).card) ^ 3
        ≤ (NX * NY) * (∑ k, (Aset k w).card) * (∑ k, (Bset k w).card) * (∑ k, (Cset k w).card) := hH
      _ ≤ (NX * NY) * (bnImageCard code .A * bnImageCard code .U) *
          (bnImageCard code .B * bnImageCard code .U) * (NC * bnImageCard code .V) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul
              · apply Nat.mul_le_mul_left
                exact hpackA w
              · exact hpackB w
            · exact hpackC w
  -- Step 4: Sum over w ∈ imgW
  let imgW : Finset (code.Alp .bnW) := imgE .W
  have himgW_card : imgW.card = bnImageCard code .W := himg_card .W
  have htotal : ∑ w ∈ imgW, ∑ k : code.M .K, (S k w).card = NC * NX * NY * NK := by
    rw [Finset.sum_comm]
    have hinner : ∀ k : code.M .K, ∑ w ∈ imgW, (S k w).card = NC * NX * NY := by
      intro k
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (code.M .C × code.M .X × code.M .Y)))
        (t := imgW)
        (f := fun p => effW code p.1 p.2.1 p.2.2 k)
        (fun p _ => Finset.mem_image.mpr ⟨mkMsg p.1 p.2.1 p.2.2 k, Finset.mem_univ _, rfl⟩)
      rw [← hfib]
      simp [NC, NX, NY, Fintype.card_prod, mul_assoc]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change NK * (NC * NX * NY) = NC * NX * NY * NK
    ring
  have hcube : (NC * NX * NY * NK) ^ 3 ≤ (bnImageCard code .W) ^ 3 * R := by
    rw [← htotal, ← himgW_card]
    exact sum_cube_le_of_uniform imgW (fun w => ∑ k, (S k w).card) R (fun w _ => hsum_k w)
  -- Step 5: Cancel NC * NX * NY > 0
  have hpos : 0 < NC * NX * NY := by
    have h1 : 0 < NC := Fintype.card_pos (α := code.M .C)
    have h2 : 0 < NX := Fintype.card_pos (α := code.M .X)
    have h3 : 0 < NY := Fintype.card_pos (α := code.M .Y)
    positivity
  have hmul : (NC * NX * NY) * (NC ^ 2 * NX ^ 2 * NY ^ 2 * NK ^ 3) ≤
      (NC * NX * NY) * (bnImageCard code .A * bnImageCard code .B *
        (bnImageCard code .U) ^ 2 * bnImageCard code .V * (bnImageCard code .W) ^ 3) := by
    calc (NC * NX * NY) * (NC ^ 2 * NX ^ 2 * NY ^ 2 * NK ^ 3)
        = (NC * NX * NY * NK) ^ 3 := by ring
      _ ≤ (bnImageCard code .W) ^ 3 * R := hcube
      _ = (NC * NX * NY) * (bnImageCard code .A * bnImageCard code .B *
            (bnImageCard code .U) ^ 2 * bnImageCard code .V * (bnImageCard code .W) ^ 3) := by
          dsimp only [R]; ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

end FixedZeroErrorCode

/-! ## Rate Inequality $F(r) \le 167$ and $\mathcal{R}_0 \subseteq \text{ZeroErrorPolytope}$ -/

lemma bnImageCard_le_cap {n : ℕ} (code : NetworkCode n) (E : Bottleneck) :
    bnImageCard code E ≤ 2 ^ (n * bnCap E) := by
  classical
  let _ := code.instFinM
  let _ := code.instFinAlp
  calc bnImageCard code E
      ≤ Fintype.card (code.Alp (bnEdge E)) := by
        unfold bnImageCard
        exact Finset.card_le_univ _
    _ ≤ 2 ^ (n * edgeCap (bnEdge E)) := code.cap_ok (bnEdge E)
    _ = 2 ^ (n * bnCap E) := by cases E <;> rfl

theorem zeroError_F_lin_le (n : ℕ) (code : NetworkCode n) (hn : 0 < n) (hze : IsZeroError code) :
    F_lin (codeRate n code) ≤ 167 := by
  let _ := code.instFinM
  let _ := code.instNeM
  have hcnt := lem_counting_converse code hze
  have hcap : bnImageCard code .A * bnImageCard code .B *
      (bnImageCard code .U) ^ 2 * bnImageCard code .V *
      (bnImageCard code .W) ^ 3 ≤ 2 ^ (n * 167) := by
    calc bnImageCard code .A * bnImageCard code .B *
          (bnImageCard code .U) ^ 2 * bnImageCard code .V *
          (bnImageCard code .W) ^ 3
        ≤ 2 ^ (n * 26) * 2 ^ (n * 24) * (2 ^ (n * 12)) ^ 2 *
          2 ^ (n * 21) * (2 ^ (n * 24)) ^ 3 := by
            gcongr
            · exact bnImageCard_le_cap code .A
            · exact bnImageCard_le_cap code .B
            · exact bnImageCard_le_cap code .U
            · exact bnImageCard_le_cap code .V
            · exact bnImageCard_le_cap code .W
      _ = 2 ^ (n * 167) := by
            simp only [← pow_mul, ← pow_add]
            congr 1; ring
  have hleNat : (Fintype.card (code.M .C)) ^ 2 * (Fintype.card (code.M .X)) ^ 2 *
      (Fintype.card (code.M .Y)) ^ 2 * (Fintype.card (code.M .K)) ^ 3 ≤ 2 ^ (n * 167) :=
    le_trans hcnt hcap
  have hleR : ((Fintype.card (code.M .C) : ℝ) ^ 2 * (Fintype.card (code.M .X) : ℝ) ^ 2 *
      (Fintype.card (code.M .Y) : ℝ) ^ 2 * (Fintype.card (code.M .K) : ℝ) ^ 3) ≤
      (2 : ℝ) ^ (n * 167) := by
    exact_mod_cast hleNat
  have hCpos : (0 : ℝ) < Fintype.card (code.M .C) := by exact_mod_cast Fintype.card_pos (α := code.M .C)
  have hXpos : (0 : ℝ) < Fintype.card (code.M .X) := by exact_mod_cast Fintype.card_pos (α := code.M .X)
  have hYpos : (0 : ℝ) < Fintype.card (code.M .Y) := by exact_mod_cast Fintype.card_pos (α := code.M .Y)
  have hKpos : (0 : ℝ) < Fintype.card (code.M .K) := by exact_mod_cast Fintype.card_pos (α := code.M .K)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hleR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog
  unfold F_lin codeRate
  rw [sum_source]
  simp only [fWeight, Nat.cast_ofNat]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (2 * (Real.logb 2 (Fintype.card (code.M .C)) / (n : ℝ)) +
      2 * (Real.logb 2 (Fintype.card (code.M .X)) / (n : ℝ)) +
      2 * (Real.logb 2 (Fintype.card (code.M .Y)) / (n : ℝ)) +
      3 * (Real.logb 2 (Fintype.card (code.M .K)) / (n : ℝ))) * (n : ℝ) ≤ 167 * (n : ℝ) := by
    have h1 : (2 * (Real.logb 2 (Fintype.card (code.M .C)) / (n : ℝ)) +
        2 * (Real.logb 2 (Fintype.card (code.M .X)) / (n : ℝ)) +
        2 * (Real.logb 2 (Fintype.card (code.M .Y)) / (n : ℝ)) +
        3 * (Real.logb 2 (Fintype.card (code.M .K)) / (n : ℝ))) * (n : ℝ) =
        2 * Real.logb 2 (Fintype.card (code.M .C)) +
        2 * Real.logb 2 (Fintype.card (code.M .X)) +
        2 * Real.logb 2 (Fintype.card (code.M .Y)) +
        3 * Real.logb 2 (Fintype.card (code.M .K)) := by
      field_simp [ne_of_gt hnR]
    rw [h1]
    push_cast at hlog
    linarith
  exact le_of_mul_le_mul_right hmul hnR

lemma isClosed_zeroErrorPolytope : IsClosed ZeroErrorPolytope := by
  unfold ZeroErrorPolytope
  refine IsClosed.inter isClosed_boxB ?_
  have hcont : Continuous F_lin := by
    unfold F_lin
    exact continuous_finsetSum _ (fun s _ => continuous_const.mul (continuous_apply s))
  exact isClosed_le hcont continuous_const

lemma supportedZero_subset_polytope : {r | IsSupportedZeroError r} ⊆ ZeroErrorPolytope := by
  intro r hr
  have hvan : IsSupportedVanishingError r := by
    rcases hr with ⟨hnn, n, hmono, hpos, codes, hze, hrate⟩
    refine ⟨hnn, n, hmono, hpos, codes, ?_, hrate⟩
    have h0 : (fun k => avgError (codes k)) = fun _ => 0 := by
      funext k; exact avgError_eq_zero_of_isZeroError (codes k) (hze k)
    rw [h0]
    exact tendsto_const_nhds
  refine ⟨supportedVanishing_subset_boxB hvan, ?_⟩
  rcases hr with ⟨_, n, _, hpos, codes, hze, hrate⟩
  by_contra hnot
  have hgt : 167 < F_lin r :=
    lt_of_not_ge (by simpa only [Set.mem_ofPred_eq, Nat.cast_ofNat] using hnot)
  set ε := (F_lin r - 167) / 10 with hε_def
  have hε : 0 < ε := by linarith
  rcases hrate .C ε hε with ⟨KC, hKC⟩
  rcases hrate .X ε hε with ⟨KX, hKX⟩
  rcases hrate .Y ε hε with ⟨KY, hKY⟩
  rcases hrate .K ε hε with ⟨KK, hKK⟩
  let k := max (max KC KX) (max KY KK)
  have hC := hKC k (le_trans (le_max_left _ _) (le_max_left _ _))
  have hX := hKX k (le_trans (le_max_right _ _) (le_max_left _ _))
  have hY := hKY k (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK := hKK k (le_trans (le_max_right _ _) (le_max_right _ _))
  have hF := zeroError_F_lin_le (n k) (codes k) (hpos k) (hze k)
  unfold F_lin at hF hε_def hgt
  rw [sum_source] at hF hε_def hgt
  simp only [fWeight, Nat.cast_ofNat] at hF hε_def hgt
  linarith

theorem zeroErrorRegion_subset_polytope : ZeroErrorRegion ⊆ ZeroErrorPolytope :=
  closure_minimal supportedZero_subset_polytope isClosed_zeroErrorPolytope

theorem lemCountingConverse_proof : lemCountingConverseStmt :=
  ⟨fun _ code hze => lem_counting_converse code hze,
    zeroError_F_lin_le, zeroErrorRegion_subset_polytope⟩

end DirectedCoding.Network.ZeroErrorConverse
