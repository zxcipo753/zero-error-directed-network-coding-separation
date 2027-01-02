module

public import DirectedCoding.Network.SpecGate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace DirectedCoding.Network.GF8Field

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate

/-!
# Finite Field $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3 + t + 1)$, Unordered Pairs, and Fiber Control
-/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma gf8_add_self (a : GF8) : a + a = 0 := by
  funext i; exact zmod2_add_self (a i)

lemma gf8_sub_eq_add (a b : GF8) : a - b = a + b := by
  funext i; exact zmod2_sub_eq_add (a i) (b i)

lemma gf8_add_cancel_right (a b : GF8) : (a + b) + b = a := by
  rw [add_assoc, gf8_add_self, add_zero]

lemma gf8_add_cancel_left (a b : GF8) : a + (a + b) = b := by
  rw [← add_assoc, gf8_add_self, zero_add]

lemma gf8_eq_iff_add_eq_zero (a b : GF8) : a = b ↔ a + b = 0 := by
  constructor
  · rintro rfl; exact gf8_add_self a
  · intro h
    have := congrArg (· + b) h
    rw [gf8_add_cancel_right, zero_add] at this
    exact this

lemma gf8Mul_comm (a b : GF8) : gf8Mul a b = gf8Mul b a := by
  funext i; fin_cases i <;> simp [gf8Mul] <;> ring

lemma gf8Mul_assoc (a b c : GF8) : gf8Mul (gf8Mul a b) c = gf8Mul a (gf8Mul b c) := by
  funext i
  fin_cases i <;> simp [gf8Mul] <;>
    (have h0 := a 0; have h1 := a 1; have h2 := a 2;
     have k0 := b 0; have k1 := b 1; have k2 := b 2;
     have m0 := c 0; have m1 := c 1; have m2 := c 2;
     ring)

lemma gf8Mul_add (a b c : GF8) : gf8Mul a (b + c) = gf8Mul a b + gf8Mul a c := by
  funext i; fin_cases i <;> simp [gf8Mul] <;> ring

lemma gf8_add_mul (a b c : GF8) : gf8Mul (a + b) c = gf8Mul a c + gf8Mul b c := by
  rw [gf8Mul_comm, gf8Mul_add, gf8Mul_comm c a, gf8Mul_comm c b]

lemma gf8Mul_one (a : GF8) : gf8Mul a gf8One = a := by
  funext i; fin_cases i <;> simp [gf8Mul, gf8One]

lemma gf8_one_mul (a : GF8) : gf8Mul gf8One a = a := by
  rw [gf8Mul_comm, gf8Mul_one]

lemma gf8Mul_zero (a : GF8) : gf8Mul a 0 = 0 := by
  funext i; fin_cases i <;> simp [gf8Mul]

lemma gf8_zero_mul (a : GF8) : gf8Mul 0 a = 0 := by
  rw [gf8Mul_comm, gf8Mul_zero]

def gf8Sq (a : GF8) : GF8 := gf8Mul a a

def gf8Inv (a : GF8) : GF8 := gf8Mul (gf8Sq a) (gf8Sq (gf8Sq a))

def gf8OfBits (b0 b1 b2 : ZMod 2) : GF8
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

lemma gf8_eq_ofBits (a : GF8) : a = gf8OfBits (a 0) (a 1) (a 2) := by
  funext i; fin_cases i <;> rfl

lemma gf8Mul_inv_cancel {a : GF8} (ha : a ≠ 0) : gf8Mul a (gf8Inv a) = gf8One := by
  rw [gf8_eq_ofBits a] at ha ⊢
  generalize a 0 = b0 at ha ⊢
  generalize a 1 = b1 at ha ⊢
  generalize a 2 = b2 at ha ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  · exact absurd (by funext i; fin_cases i <;> rfl) ha
  all_goals (funext i; fin_cases i <;> decide)

lemma gf8_inv_mul_cancel {a : GF8} (ha : a ≠ 0) : gf8Mul (gf8Inv a) a = gf8One := by
  rw [gf8Mul_comm]; exact gf8Mul_inv_cancel ha

lemma gf8Mul_eq_zero_iff (a b : GF8) : gf8Mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have := congrArg (gf8Mul (gf8Inv a)) h
      rw [← gf8Mul_assoc, gf8_inv_mul_cancel ha, gf8_one_mul, gf8Mul_zero] at this
      exact this
  · rintro (rfl | rfl)
    · exact gf8_zero_mul _
    · exact gf8Mul_zero _

lemma gf8Sq_injective : Function.Injective gf8Sq := by
  intro a b h
  have h1 : gf8Sq (a + b) = 0 := by
    unfold gf8Sq
    rw [gf8_add_mul, gf8Mul_add, gf8Mul_add, gf8Mul_comm b a]
    have hcross : gf8Mul a b + gf8Mul a b = 0 := gf8_add_self _
    have hsq : gf8Mul a a + gf8Mul b b = 0 := by
      rw [← gf8_eq_iff_add_eq_zero]; exact h
    calc (gf8Mul a a + gf8Mul a b) + (gf8Mul a b + gf8Mul b b)
        = (gf8Mul a a + gf8Mul b b) + (gf8Mul a b + gf8Mul a b) := by abel
      _ = 0 + 0 := by rw [hsq, hcross]
      _ = 0 := by simp
  have h2 := (gf8Mul_eq_zero_iff (a + b) (a + b)).mp h1
  have h3 : a + b = 0 := by rcases h2 with h2 | h2 <;> exact h2
  exact (gf8_eq_iff_add_eq_zero a b).mpr h3

lemma card_gf8 : Fintype.card GF8 = 8 := by
  simp [GF8, ZMod.card]

/-! ## Quadratic Identity (6) and Exact Decoder Algebra -/

lemma gf8_quad_identity (α β x y z : GF8) :
    gf8Mul z z + gf8Mul (α + x + y) z + (β + gf8Mul x y) =
      gf8Mul α z + β + gf8Mul (z + x) (z + y) := by
  rw [gf8_add_mul, gf8_add_mul, gf8_add_mul, gf8Mul_add, gf8Mul_add, gf8Mul_comm z y]
  calc gf8Mul z z + (gf8Mul α z + gf8Mul x z + gf8Mul y z) + (β + gf8Mul x y)
      = gf8Mul α z + β + gf8Mul z z + gf8Mul x z + gf8Mul y z + gf8Mul x y := by abel
    _ = gf8Mul α z + β + (gf8Mul z z + gf8Mul y z + (gf8Mul x z + gf8Mul x y)) := by abel

lemma gf8_quad_at_x (α β x y : GF8) :
    gf8Mul x x + gf8Mul (α + x + y) x + (β + gf8Mul x y) = gf8Mul α x + β := by
  rw [gf8_quad_identity α β x y x, gf8_add_self, gf8_zero_mul, add_zero]

lemma gf8_quad_at_y (α β x y : GF8) :
    gf8Mul y y + gf8Mul (α + x + y) y + (β + gf8Mul x y) = gf8Mul α y + β := by
  rw [gf8_quad_identity α β x y y, gf8_add_self, gf8Mul_zero, add_zero]

lemma gf8_recover_e_from_point (d e z v : GF8) (hv : gf8Mul z z + gf8Mul d z + e = v) :
    v + gf8Mul z z + gf8Mul d z = e := by
  rw [← hv]
  calc gf8Mul z z + gf8Mul d z + e + gf8Mul z z + gf8Mul d z
      = e + (gf8Mul z z + gf8Mul z z) + (gf8Mul d z + gf8Mul d z) := by abel
    _ = e := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]

lemma gf8_recover_slope (α β x y : GF8) (hne : x ≠ y) :
    gf8Mul ((gf8Mul α x + β) + (gf8Mul α y + β)) (gf8Inv (x + y)) = α := by
  have hxy : x + y ≠ 0 := by
    intro h0; exact hne ((gf8_eq_iff_add_eq_zero x y).mpr h0)
  have hdiff : (gf8Mul α x + β) + (gf8Mul α y + β) = gf8Mul α (x + y) := by
    rw [gf8Mul_add]
    calc gf8Mul α x + β + (gf8Mul α y + β)
        = gf8Mul α x + gf8Mul α y + (β + β) := by abel
      _ = gf8Mul α x + gf8Mul α y := by rw [gf8_add_self, add_zero]
  rw [hdiff, gf8Mul_assoc, gf8Mul_inv_cancel hxy, gf8Mul_one]

lemma gf8_recover_intercept (α β x : GF8) :
    (gf8Mul α x + β) + gf8Mul α x = β := by
  calc gf8Mul α x + β + gf8Mul α x
      = β + (gf8Mul α x + gf8Mul α x) := by abel
    _ = β := by rw [gf8_add_self, add_zero]

/-! ## Unordered Pairs of $\mathbb{F}_8$ (`36` pairs, `36^4 ≤ 2^21`) -/

def gf8ToFin (a : GF8) : Fin 8 :=
  ⟨(a 0).val + 2 * (a 1).val + 4 * (a 2).val, by
    have h0 : (a 0).val < 2 := ZMod.val_lt _
    have h1 : (a 1).val < 2 := ZMod.val_lt _
    have h2 : (a 2).val < 2 := ZMod.val_lt _
    omega⟩

def gf8OfFin (k : Fin 8) : GF8
  | ⟨0, _⟩ => ((k.val % 2 : ℕ) : ZMod 2)
  | ⟨1, _⟩ => (((k.val / 2) % 2 : ℕ) : ZMod 2)
  | ⟨2, _⟩ => ((k.val / 4 : ℕ) : ZMod 2)

def gf8EquivFin8 : GF8 ≃ Fin 8 where
  toFun := gf8ToFin
  invFun := gf8OfFin
  left_inv a := by
    rw [gf8_eq_ofBits a]
    generalize a 0 = b0; generalize a 1 = b1; generalize a 2 = b2
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
      (funext i; fin_cases i <;> decide)
  right_inv k := by
    fin_cases k <;> decide

lemma gf8OfFin_gf8ToFin (x : GF8) : gf8OfFin (gf8ToFin x) = x :=
  gf8EquivFin8.left_inv x

abbrev UnorderedPairGF8 : Type := {p : Fin 8 × Fin 8 // p.1 ≤ p.2}

def mkUnorderedPair (x y : GF8) : UnorderedPairGF8 :=
  let ix := gf8ToFin x
  let iy := gf8ToFin y
  if h : ix ≤ iy then ⟨(ix, iy), h⟩ else ⟨(iy, ix), le_of_not_ge h⟩

def unorderedPairSum (u : UnorderedPairGF8) : GF8 :=
  gf8OfFin u.1.1 + gf8OfFin u.1.2

def unorderedPairMul (u : UnorderedPairGF8) : GF8 :=
  gf8Mul (gf8OfFin u.1.1) (gf8OfFin u.1.2)

lemma unorderedPairSum_mk (x y : GF8) : unorderedPairSum (mkUnorderedPair x y) = x + y := by
  dsimp only [unorderedPairSum, mkUnorderedPair]
  split_ifs
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin]
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin, add_comm]

lemma unorderedPairMul_mk (x y : GF8) : unorderedPairMul (mkUnorderedPair x y) = gf8Mul x y := by
  dsimp only [unorderedPairMul, mkUnorderedPair]
  split_ifs
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin]
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin, gf8Mul_comm]

lemma card_unorderedPairGF8 : Fintype.card UnorderedPairGF8 = 36 := by
  decide

lemma card_four_unorderedPairs_le : Fintype.card (Fin 4 → UnorderedPairGF8) ≤ 2 ^ 21 := by
  rw [Fintype.card_fun, card_unorderedPairGF8, Fintype.card_fin]
  norm_num

/-! ## Single-Coordinate Quadratic Fiber Profile (`120 > 64`) -/

lemma gf8_roots_unique {x y u v : GF8}
    (hsum : x + y = u + v) (hmul : gf8Mul x y = gf8Mul u v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hprod : gf8Mul (u + x) (u + y) = 0 := by
    calc gf8Mul (u + x) (u + y)
        = gf8Mul u u + gf8Mul u (x + y) + gf8Mul x y := by
            rw [gf8_add_mul, gf8Mul_add, gf8Mul_add, gf8Mul_comm x u, gf8Mul_add]
            abel
      _ = gf8Mul u u + gf8Mul u (u + v) + gf8Mul u v := by rw [hsum, hmul]
      _ = (gf8Mul u u + gf8Mul u u) + (gf8Mul u v + gf8Mul u v) := by
            rw [gf8Mul_add]; abel
      _ = 0 := by rw [gf8_add_self, gf8_add_self, add_zero]
  rcases (gf8Mul_eq_zero_iff _ _).mp hprod with hux | huy
  · left
    have hu : u = x := (gf8_eq_iff_add_eq_zero u x).mpr hux
    subst hu
    have hv : v = y := by
      have := congrArg (u + ·) hsum
      rw [gf8_add_cancel_left, gf8_add_cancel_left] at this
      exact this.symm
    exact ⟨rfl, hv⟩
  · right
    have hu : u = y := (gf8_eq_iff_add_eq_zero u y).mpr huy
    subst hu
    have hv : v = x := by
      have := congrArg (· + u) hsum
      rw [gf8_add_cancel_right, add_comm u v, gf8_add_cancel_right] at this
      exact this.symm
    exact ⟨rfl, hv⟩

lemma mem_quadFiberLineSlice {de ab xy : GF8 × GF8} :
    xy ∈ quadFiberLineSlice de ab ↔ quadParams ab.1 ab.2 xy.1 xy.2 = de := by
  unfold quadFiberLineSlice
  simp

lemma mem_quadFiber {de : GF8 × GF8} {q : (GF8 × GF8) × (GF8 × GF8)} :
    q ∈ quadFiber de ↔ quadParams q.1.1 q.1.2 q.2.1 q.2.2 = de := by
  unfold quadFiber
  simp

lemma quadFiberLineSlice_eq_pair (de : GF8 × GF8) (x y : GF8) :
    quadFiberLineSlice de (de.1 + x + y, de.2 + gf8Mul x y) = {(x, y), (y, x)} := by
  rcases de with ⟨d, e⟩
  ext ⟨u, v⟩
  rw [mem_quadFiberLineSlice]
  simp only [quadParams, Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hsum : x + y = u + v := by
      have := congrArg (d + ·) h1
      have hlhs : d + (d + x + y + u + v) = (x + y) + (u + v) := by
        calc d + (d + x + y + u + v)
            = (d + d) + ((x + y) + (u + v)) := by abel
          _ = (x + y) + (u + v) := by rw [gf8_add_self, zero_add]
      rw [hlhs, gf8_add_self] at this
      exact (gf8_eq_iff_add_eq_zero (x + y) (u + v)).mpr this
    have hmul : gf8Mul x y = gf8Mul u v := by
      have := congrArg (e + ·) h2
      have hlhs : e + (e + gf8Mul x y + gf8Mul u v) = gf8Mul x y + gf8Mul u v := by
        calc e + (e + gf8Mul x y + gf8Mul u v)
            = (e + e) + (gf8Mul x y + gf8Mul u v) := by abel
          _ = gf8Mul x y + gf8Mul u v := by rw [gf8_add_self, zero_add]
      rw [hlhs, gf8_add_self] at this
      exact (gf8_eq_iff_add_eq_zero _ _).mpr this
    exact gf8_roots_unique hsum hmul
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · constructor
      · calc d + u + v + u + v = d + (u + u) + (v + v) := by abel
          _ = d := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
      · calc e + gf8Mul u v + gf8Mul u v = e + (gf8Mul u v + gf8Mul u v) := by abel
          _ = e := by rw [gf8_add_self, add_zero]
    · constructor
      · calc d + v + u + u + v = d + (u + u) + (v + v) := by abel
          _ = d := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
      · rw [gf8Mul_comm v u]
        calc e + gf8Mul u v + gf8Mul u v = e + (gf8Mul u v + gf8Mul u v) := by abel
          _ = e := by rw [gf8_add_self, add_zero]

private lemma obstruction_imgL (d e : GF8) :
    ((quadFiber (d, e)).image (fun q => lineObsLeft q.1.1 q.1.2 q.2.1)).card = 8 := by
  let phi : GF8 → GF8 × GF8 := fun x => (x, gf8Mul x x + gf8Mul d x + e)
  have hEq : (quadFiber (d, e)).image (fun q => lineObsLeft q.1.1 q.1.2 q.2.1) =
      Finset.univ.image phi := by
    ext p
    simp only [Finset.mem_image, mem_quadFiber, Finset.mem_univ, true_and, quadParams, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨x, ?_⟩
      dsimp only [phi, lineObsLeft]
      rw [← h1, ← h2]
      exact Prod.ext rfl (gf8_quad_at_x a b x y)
    · rintro ⟨x, rfl⟩
      refine ⟨((d, e + gf8Mul x x), (x, x)), ?_, ?_⟩
      · exact ⟨by rw [add_assoc, gf8_add_self, add_zero],
               by rw [add_assoc, gf8_add_self, add_zero]⟩
      · dsimp only [phi, lineObsLeft]
        exact Prod.ext rfl (by
          rw [add_comm e (gf8Mul x x), ← add_assoc, add_comm (gf8Mul d x) (gf8Mul x x)])
  rw [hEq, Finset.card_image_of_injective]
  · exact card_gf8
  · intro x₁ x₂ h; exact (Prod.mk.inj h).1

private lemma obstruction_imgR (d e : GF8) :
    ((quadFiber (d, e)).image (fun q => lineObsRight q.1.1 q.1.2 q.2.2)).card = 8 := by
  let phi : GF8 → GF8 × GF8 := fun y => (y, gf8Mul y y + gf8Mul d y + e)
  have hEq : (quadFiber (d, e)).image (fun q => lineObsRight q.1.1 q.1.2 q.2.2) =
      Finset.univ.image phi := by
    ext p
    simp only [Finset.mem_image, mem_quadFiber, Finset.mem_univ, true_and, quadParams, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨y, ?_⟩
      dsimp only [phi, lineObsRight]
      rw [← h1, ← h2]
      exact Prod.ext rfl (gf8_quad_at_y a b x y)
    · rintro ⟨y, rfl⟩
      refine ⟨((d, e + gf8Mul y y), (y, y)), ?_, ?_⟩
      · exact ⟨by rw [add_assoc, gf8_add_self, add_zero],
               by rw [add_assoc, gf8_add_self, add_zero]⟩
      · dsimp only [phi, lineObsRight]
        exact Prod.ext rfl (by
          rw [add_comm e (gf8Mul y y), ← add_assoc, add_comm (gf8Mul d y) (gf8Mul y y)])
  rw [hEq, Finset.card_image_of_injective]
  · exact card_gf8
  · intro y₁ y₂ h; exact (Prod.mk.inj h).1

private lemma quadFiber_card (d e : GF8) : (quadFiber (d, e)).card = 64 := by
  let phi : GF8 × GF8 → (GF8 × GF8) × (GF8 × GF8) :=
    fun p => ((d + p.1 + p.2, e + gf8Mul p.1 p.2), p)
  have hEq : quadFiber (d, e) = Finset.univ.image phi := by
    ext ⟨⟨a, b⟩, ⟨x, y⟩⟩
    rw [mem_quadFiber, Finset.mem_image]
    simp only [quadParams, phi, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
      · have := congrArg (· + x + y) h1
        calc d + x + y = a + x + y + x + y := this.symm
          _ = a + (x + x) + (y + y) := by abel
          _ = a := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
      · have := congrArg (· + gf8Mul x y) h2
        calc e + gf8Mul x y = b + gf8Mul x y + gf8Mul x y := this.symm
          _ = b + (gf8Mul x y + gf8Mul x y) := by abel
          _ = b := by rw [gf8_add_self, add_zero]
    · rintro ⟨⟨x', y'⟩, ⟨rfl, rfl⟩, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      constructor
      · calc d + x' + y' + x' + y' = d + (x' + x') + (y' + y') := by abel
          _ = d := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
      · calc e + gf8Mul x' y' + gf8Mul x' y' = e + (gf8Mul x' y' + gf8Mul x' y') := by abel
          _ = e := by rw [gf8_add_self, add_zero]
  rw [hEq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · intro p₁ p₂ hp; exact (Prod.mk.inj hp).2

theorem obstruction_fiber_profile (de : GF8 × GF8) :
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 1)).card = 8 ∧
    (Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice de ab).card = 2)).card = 28 ∧
    (∑ ab : GF8 × GF8, (quadFiberLineSlice de ab).card ^ 2) = 120 ∧
    ((quadFiber de).image (fun q => lineObsLeft q.1.1 q.1.2 q.2.1)).card *
      ((quadFiber de).image (fun q => lineObsRight q.1.1 q.1.2 q.2.2)).card = 64 := by
  rcases de with ⟨d, e⟩
  let S1 := Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice (d, e) ab).card = 1)
  let S2 := Finset.univ.filter (fun ab : GF8 × GF8 => (quadFiberLineSlice (d, e) ab).card = 2)
  have hS1_eq : S1 = Finset.univ.image (fun x : GF8 => (d, e + gf8Sq x)) := by
    ext ⟨a, b⟩
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcard
      obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_pos.mp (by omega : 0 < (quadFiberLineSlice (d, e) (a, b)).card)
      rw [mem_quadFiberLineSlice, quadParams, Prod.mk.injEq] at hmem
      have ha : a = d + x + y := by
        have := congrArg (· + x + y) hmem.1
        calc a = a + (x + x) + (y + y) := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
          _ = a + x + y + x + y := by abel
          _ = d + x + y := this
      have hb : b = e + gf8Mul x y := by
        have := congrArg (· + gf8Mul x y) hmem.2
        calc b = b + (gf8Mul x y + gf8Mul x y) := by rw [gf8_add_self, add_zero]
          _ = b + gf8Mul x y + gf8Mul x y := by abel
          _ = e + gf8Mul x y := this
      have hslice : quadFiberLineSlice (d, e) (a, b) = {(x, y), (y, x)} := by
        rw [ha, hb]; exact quadFiberLineSlice_eq_pair (d, e) x y
      rw [hslice] at hcard
      have hxy : x = y := by
        by_contra hne
        have hnePair : (x, y) ≠ (y, x) := fun hp => hne (Prod.mk.inj hp).1
        rw [Finset.card_pair hnePair] at hcard
        omega
      subst hxy
      refine ⟨x, ?_⟩
      rw [ha, hb, add_assoc, gf8_add_self, add_zero]
      rfl
    · rintro ⟨x, hEq⟩
      rw [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      have hslice := quadFiberLineSlice_eq_pair (d, e) x x
      dsimp only at hslice
      rw [add_assoc, gf8_add_self, add_zero] at hslice
      change (quadFiberLineSlice (d, e) (d, e + gf8Mul x x)).card = 1
      rw [hslice]
      simp
  have hcard1 : S1.card = 8 := by
    rw [hS1_eq, Finset.card_image_of_injective]
    · exact card_gf8
    · intro x₁ x₂ h
      rw [Prod.mk.injEq] at h
      have hsq : gf8Sq x₁ = gf8Sq x₂ := by
        have := congrArg (e + ·) h.2
        rw [gf8_add_cancel_left, gf8_add_cancel_left] at this
        exact this
      exact gf8Sq_injective hsq
  have hcard_le2 : ∀ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card = 0 ∨
      (quadFiberLineSlice (d, e) ab).card = 1 ∨ (quadFiberLineSlice (d, e) ab).card = 2 := by
    intro ⟨a, b⟩
    by_cases hne : (quadFiberLineSlice (d, e) (a, b)).Nonempty
    · rcases hne with ⟨⟨x, y⟩, hmem⟩
      rw [mem_quadFiberLineSlice, quadParams, Prod.mk.injEq] at hmem
      have ha : a = d + x + y := by
        have := congrArg (· + x + y) hmem.1
        calc a = a + (x + x) + (y + y) := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]
          _ = a + x + y + x + y := by abel
          _ = d + x + y := this
      have hb : b = e + gf8Mul x y := by
        have := congrArg (· + gf8Mul x y) hmem.2
        calc b = b + (gf8Mul x y + gf8Mul x y) := by rw [gf8_add_self, add_zero]
          _ = b + gf8Mul x y + gf8Mul x y := by abel
          _ = e + gf8Mul x y := this
      have hslice : quadFiberLineSlice (d, e) (a, b) = {(x, y), (y, x)} := by
        rw [ha, hb]; exact quadFiberLineSlice_eq_pair (d, e) x y
      rw [hslice]
      by_cases hxy : x = y
      · subst hxy; right; left; simp
      · right; right; exact Finset.card_pair (fun hp => hxy (Prod.mk.inj hp).1)
    · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hsum1 : ∑ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card = 64 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := quadFiber (d, e))
      (t := (Finset.univ : Finset (GF8 × GF8))) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [quadFiber_card d e] at hfib
    rw [hfib]
    apply Finset.sum_congr rfl
    intro ab _
    have hEqAb : (quadFiber (d, e)).filter (fun q => q.1 = ab) =
        (quadFiberLineSlice (d, e) ab).image (fun xy => (ab, xy)) := by
      ext ⟨ab', xy⟩
      simp only [Finset.mem_filter, mem_quadFiber, Finset.mem_image, mem_quadFiberLineSlice,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨xy, h1, rfl, rfl⟩
      · rintro ⟨xy', h1, rfl, rfl⟩; exact ⟨h1, rfl⟩
    rw [hEqAb, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hsum1_split : ∑ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card = S1.card + 2 * S2.card := by
    have hpt : ∀ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card =
        (if (quadFiberLineSlice (d, e) ab).card = 1 then 1 else 0) +
        2 * (if (quadFiberLineSlice (d, e) ab).card = 2 then 1 else 0) := by
      intro ab
      rcases hcard_le2 ab with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun ab _ => hpt ab), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.card_filter, ← Finset.card_filter]
  have hcard2 : S2.card = 28 := by omega
  have hsum2 : ∑ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card ^ 2 = 120 := by
    have hpt : ∀ ab : GF8 × GF8, (quadFiberLineSlice (d, e) ab).card ^ 2 =
        (if (quadFiberLineSlice (d, e) ab).card = 1 then 1 else 0) +
        4 * (if (quadFiberLineSlice (d, e) ab).card = 2 then 1 else 0) := by
      intro ab
      rcases hcard_le2 ab with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun ab _ => hpt ab), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.card_filter, ← Finset.card_filter]
    change S1.card + 4 * S2.card = 120
    omega
  exact ⟨hcard1, hcard2, hsum2, by rw [obstruction_imgL d e, obstruction_imgR d e]⟩

end DirectedCoding.Network.GF8Field
