module
public import DirectedCoding.Network.ZeroErrorConverse

@[expose] public section
noncomputable section
namespace DirectedCoding.Entropy
open Finset
open DirectedCoding.Network.SpecDefs DirectedCoding.Network.GraphModel
open DirectedCoding.Network.ZeroErrorConverse

variable {Ω A B C D : Type} [Fintype Ω]

open scoped Classical in
def cell (f : Ω → A) (x : Ω) := univ.filter fun y => f y = f x
def size (f : Ω → A) (x : Ω) : ℝ := (cell f x).card
def total (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω
def L (f : Ω → A) : ℝ := ∑ x, Real.log (size f x)
/-- Shannon entropy in bits under the uniform distribution, using the
probability of each observed word at each input, including repetitions. -/
def bits (f : Ω → A) : ℝ := (Real.log (total Ω) - L f / total Ω) / Real.log ((2 : ℕ) : ℝ)  -- Entropy in bits from uniform fiber sizes.

lemma mem_cell (f : Ω → A) (x y : Ω) : y ∈ cell f x ↔ f y = f x := by
  simp [cell]

theorem pos (f : Ω → A) (x : Ω) : 0 < size f x := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, (mem_cell _ _ _).2 rfl⟩)

lemma size_eq (f : Ω → A) {x y : Ω} (e : f x = f y) : size f x = size f y := by
  have he : cell f x = cell f y := by ext z; rw [mem_cell, mem_cell, e]
  rw [size, size, he]

lemma tot_pos [Nonempty Ω] : 0 < total Ω := Nat.cast_pos.mpr Fintype.card_pos

lemma L_mono (f : Ω → A) (g : Ω → B)
    (h : ∀ x y, f x = f y → g x = g y) : L f ≤ L g := by
  apply sum_le_sum
  intro x _
  apply Real.log_le_log (pos _ _)
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun y hy => (mem_cell _ _ _).2 (h y x ((mem_cell _ _ _).1 hy))

open scoped Classical in
def pairs (f : Ω → A) := (univ : Finset (Ω × Ω)).filter fun p => f p.2 = f p.1

lemma in_pairs (f : Ω → A) (p : Ω × Ω) : p ∈ pairs f ↔ f p.2 = f p.1 := by
  simp [pairs]

lemma average_left (s : Ω → A) (v : Ω → ℝ) :
    ∑ p ∈ pairs s, v p.1 / size s p.1 = ∑ x, v x := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  have he : (pairs s).filter (fun p => p.1 = x) = {x} ×ˢ cell s x := by
    ext ⟨a,b⟩
    simp only [mem_filter, in_pairs, mem_product, mem_singleton, mem_cell]
    grind
  rw [he, sum_product, sum_singleton]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  change size s x * (v x / size s x) = _
  exact mul_div_cancel₀ _ (pos _ _).ne'

lemma average_right (s : Ω → A) (v : Ω → ℝ) :
    ∑ p ∈ pairs s, v p.2 / size s p.1 = ∑ x, v x := by
  rw [← average_left s v]
  apply sum_bij (fun p _ => p.swap)
  · exact fun p hp => (in_pairs _ _).2 ((in_pairs _ _).1 hp).symm
  · exact fun _ _ _ _ e => Prod.swap_injective e
  · exact fun p hp => ⟨p.swap, (in_pairs _ _).2 ((in_pairs _ _).1 hp).symm, rfl⟩
  · intro p hp
    simp only [Prod.fst_swap, size_eq s ((in_pairs _ _).1 hp)]

/-- Complete every C-slice independently. Each cell of the ambient grid
has mass 1 / |fiber(W,K)|. The decoder at T separates the completions. -/
lemma packing (f : Ω → A) (g : Ω → B) (s : Ω → C) (h : Ω → D)
    (hf : ∀ x y, f x = f y → h x = h y)
    (hg : ∀ x y, g x = g y → h x = h y)
    (hs : ∀ x y, s x = s y → h x = h y)
    (hi : ∀ x y u v, s y = s x → s v = s u → f x = f u → g y = g v → x = u ∧ y = v) :
    ∑ p ∈ pairs s, size f p.1 * size g p.2 / size h p.1 ≤ total Ω := by
  classical
  let R (p : Ω × Ω) := cell f p.1 ×ˢ cell g p.2
  let w (p : Ω × Ω) := (1 : ℝ) / size h p.1
  have dis : (↑(pairs s) : Set (Ω × Ω)).PairwiseDisjoint R := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,b⟩ := mem_product.mp hz
    obtain ⟨a',b'⟩ := mem_product.mp hz'
    have e := hi p.1 p.2 q.1 q.2 ((in_pairs _ _).1 hp) ((in_pairs _ _).1 hq)
      (((mem_cell _ _ _).1 a).symm.trans ((mem_cell _ _ _).1 a'))
      (((mem_cell _ _ _).1 b).symm.trans ((mem_cell _ _ _).1 b'))
    exact ne (Prod.ext e.1 e.2)
  have sub : (pairs s).biUnion R ⊆ pairs h := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    exact (in_pairs _ _).2 ((hg _ _ ((mem_cell _ _ _).1 b)).trans
      ((hs _ _ ((in_pairs _ _).1 hp)).trans (hf _ _ ((mem_cell _ _ _).1 a)).symm))
  calc
    _ = ∑ z ∈ (pairs s).biUnion R, w z := by
      rw [sum_biUnion dis]
      refine sum_congr rfl fun p _ => ?_
      have cw : ∀ z ∈ R p, w z = 1 / size h p.1 := by
        intro z hz
        unfold w
        rw [size_eq h (hf _ _ ((mem_cell _ _ _).1 (mem_product.mp hz).1))]
      rw [sum_congr rfl cw, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      unfold size
      ring
    _ ≤ ∑ z ∈ pairs h, w z := sum_le_sum_of_subset_of_nonneg sub
      (fun z _ _ => div_nonneg zero_le_one (pos h z.1).le)
    _ = total Ω := by
      simpa [total, w] using average_left h (fun _ => 1)

lemma resample (f : Ω → A) (g : Ω → B) (s : Ω → C) (h : Ω → D)
    (hf : ∀ x y, f x = f y → h x = h y)
    (hg : ∀ x y, g x = g y → h x = h y)
    (hs : ∀ x y, s x = s y → h x = h y)
    (hi : ∀ x y u v, s y = s x → s v = s u → f x = f u → g y = g v → x = u ∧ y = v) :
    L f + L g + L s ≤ L h := by
  have bound := packing f g s h hf hg hs hi
  have step : ∀ p ∈ pairs s,
      Real.log (size f p.1) / size s p.1 + Real.log (size g p.2) / size s p.1 +
      Real.log (size s p.1) / size s p.1 - Real.log (size h p.1) / size s p.1 ≤
      size f p.1 * size g p.2 / size h p.1 - 1 / size s p.1 := by
    intro p _
    have a := pos f p.1
    have b := pos g p.2
    have c := pos s p.1
    have d := pos h p.1
    have e := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (mul_pos a b) c) d)
    rw [Real.log_div (by positivity) d.ne', Real.log_mul (by positivity) c.ne',
      Real.log_mul a.ne' b.ne'] at e
    rw [← add_div, ← add_div, ← sub_div]
    apply (div_le_div_of_nonneg_right e c.le).trans
    exact le_of_eq (by field_simp)
  have le := sum_le_sum step
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    average_left s (fun x => Real.log (size f x)),
    average_right s (fun x => Real.log (size g x)),
    average_left s (fun x => Real.log (size s x)),
    average_left s (fun x => Real.log (size h x)),
    average_left s (fun _ => 1), sum_const, card_univ, nsmul_eq_mul, mul_one] at le
  exact sub_nonpos.mp (le.trans (sub_nonpos.mpr bound))

def joint (f : Ω → A) (g : Ω → B) (x : Ω) := (f x, g x)

lemma prod_sum (f : Ω → A) (g : Ω → B) :
    ∑ x, size f x * size g x / size (joint f g) x ≤ total Ω * total Ω := by
  classical
  let R (x : Ω) := cell f x ×ˢ cell g x
  let cost (x : Ω) := 1 / size (joint f g) x
  have one : ∀ p : Ω × Ω, ∑ x : Ω, (if p ∈ R x then cost x else 0) ≤ 1 := by
    intro p
    rw [← sum_filter]
    by_cases hv : ∃ x, p ∈ R x
    · obtain ⟨x,hx⟩ := hv
      have eq : (univ.filter fun y => p ∈ R y) = cell (joint f g) x := by
        ext y
        simp only [R, mem_filter, mem_univ, true_and, mem_product, mem_cell,
          joint, Prod.mk.injEq] at hx ⊢
        grind
      rw [eq, sum_congr rfl (show ∀ y ∈ cell (joint f g) x, cost y = cost x from
        fun y hy => by unfold cost; rw [size_eq _ ((mem_cell _ _ _).1 hy)]),
        sum_const, nsmul_eq_mul]
      change size (joint f g) x * (1 / size (joint f g) x) ≤ 1
      exact (mul_div_cancel₀ _ (pos _ _).ne').le
    · simp [show ∀ x, p ∉ R x from not_exists.mp hv]
  calc
    _ = ∑ x : Ω, ∑ p : Ω × Ω, if p ∈ R x then cost x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        card_product, Nat.cast_mul]
      unfold cost size
      ring
    _ ≤ _ := by
      rw [sum_comm]
      simpa [total, Fintype.card_prod] using sum_le_sum (s := univ) (fun p _ => one p)

lemma subadd [Nonempty Ω] (f : Ω → A) (g : Ω → B) :
    L f + L g ≤ L (joint f g) + total Ω * Real.log (total Ω) := by
  have t := tot_pos (Ω := Ω)
  have step : ∀ x ∈ (univ : Finset Ω),
      Real.log (size f x) + Real.log (size g x) - Real.log (size (joint f g) x) -
      Real.log (total Ω) ≤ size f x * size g x / size (joint f g) x / total Ω - 1 := by
    intro x _
    have a := pos f x
    have b := pos g x
    have c := pos (joint f g) x
    have e := Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos a b) c) t)
    rw [Real.log_div (by positivity) t.ne', Real.log_div (by positivity) c.ne',
      Real.log_mul a.ne' b.ne'] at e
    exact e
  have le := sum_le_sum step
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at le
  have bd := (div_le_iff₀ t).mpr (prod_sum f g)
  unfold L total at *
  linarith

lemma key [Nonempty Ω] (w : Ω → A) (a : Ω → B) (u : Ω → C) (k : Ω → D)
    (hk : ∀ x y, w x = w y → a x = a y → u x = u y → k x = k y) :
    L w + L a + L u ≤ L (joint a (joint w k)) + 2 * (total Ω * Real.log (total Ω)) := by
  have h := L_mono (joint (joint w a) u) (joint a (joint w k)) (by
    intro x y e
    simp only [joint, Prod.mk.injEq] at e ⊢
    exact ⟨e.1.2, e.1.1, hk x y e.1.1 e.1.2 e.2⟩)
  linarith [subadd w a, subadd (joint w a) u]

lemma bits_key [Nonempty Ω] (w : Ω → A) (a : Ω → B) (u : Ω → C) (k : Ω → D)
    (hk : ∀ x y, w x = w y → a x = a y → u x = u y → k x = k y) :
    bits (joint a (joint w k)) ≤ bits w + bits a + bits u := by
  have t := tot_pos (Ω := Ω)
  have b : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bits
  rw [Nat.cast_ofNat]
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ b.le
  field_simp
  linarith [key w a u k hk]

lemma bits_le [Nonempty Ω] (f : Ω → A) [DecidableEq A] :
    bits f ≤ Real.logb 2 ((univ.image f).card : ℝ) := by
  classical
  let r : ℝ := (univ.image f).card
  have hr : 0 < r := Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image f))
  have t := tot_pos (Ω := Ω)
  have count : ∑ x, 1 / size f x = r := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
      (fun x hx => mem_image_of_mem _ hx)]
    calc
      _ = ∑ _y ∈ univ.image f, (1 : ℝ) := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨z,_,rfl⟩ := mem_image.mp hy
        have eq : (univ.filter fun x => f x = f z) = cell f z := by ext; simp [mem_cell]
        rw [eq, sum_congr rfl (show ∀ x ∈ cell f z, 1 / size f x = 1 / size f z from
          fun x hx => by rw [size_eq _ ((mem_cell _ _ _).1 hx)]), sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (pos f z).ne'
      _ = r := by simp [r]
  have step : ∀ x ∈ (univ : Finset Ω), Real.log (total Ω) - Real.log r -
      Real.log (size f x) ≤ total Ω / r * (1 / size f x) - 1 := by
    intro x _
    have a := pos f x
    have e := Real.log_le_sub_one_of_pos (div_pos (div_pos t hr) a)
    rw [Real.log_div (by positivity) a.ne', Real.log_div t.ne' hr.ne'] at e
    simpa only [mul_one_div] using e
  have le := sum_le_sum step
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, count, div_mul_cancel₀ _ hr.ne',
    sum_const, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one] at le
  rw [show bits f = (Real.log (total Ω) - L f / total Ω) / Real.log 2 from by unfold bits; rw [Nat.cast_ofNat]]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  field_simp
  unfold L total at *
  linarith

lemma lower [Nonempty Ω] (f : Ω → A) (g : Ω → B) (s : Ω → C) (h : Ω → D)
    (hr : L f + L g + L s ≤ L h) {m : ℝ} (hm : ∀ x, size h x ≤ m) :
    3 * Real.logb 2 (total Ω) - Real.logb 2 m ≤ bits f + bits g + bits s := by
  have t := tot_pos (Ω := Ω)
  have bound : L h ≤ total Ω * Real.log m := by
    simpa [total, L] using sum_le_card_nsmul univ (fun x => Real.log (size h x))
      (Real.log m) (fun x _ => Real.log_le_log (pos h x) (hm x))
  unfold bits Real.logb
  rw [Nat.cast_ofNat]
  rw [← add_div, ← add_div, ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  field_simp
  linarith

variable {n : ℕ} (d : NetworkCode n)
abbrev Input := ∀ i, d.M i
def word (e : Bottleneck) (x : Input d) := evalBn d x e
def WK (x : Input d) := (word d .W x, x .K)
def CWK (x : Input d) := (x .C, WK d x)
def AWK (x : Input d) := (word d .A x, WK d x)
def BWK (x : Input d) := (word d .B x, WK d x)

lemma separate (hz : IsZeroError d) (x y u v : Input d)
    (ey : CWK d y = CWK d x) (ev : CWK d v = CWK d u)
    (ea : AWK d x = AWK d u) (eb : BWK d y = BWK d v) : x = u ∧ y = v := by
  have recover : ∀ a b : Input d, a .C = b .C → a .Y = b .Y → WK d a = WK d b → a = b := by
    intro a b c e w
    have k := congrArg Prod.snd w
    have z : effW d (a .C) (a .X) (a .Y) (a .K) =
        effW d (b .C) (b .X) (b .Y) (b .K) := congrArg Prod.fst w
    change a .K = b .K at k
    rw [c,e,k] at z
    funext i
    cases i
    · exact c
    · exact TX_inj d hz z
    · exact e
    · exact k
  have cy : y .C = x .C := congrArg Prod.fst ey
  have cv : v .C = u .C := congrArg Prod.fst ev
  have b : effB d (y .C) (y .Y) = effB d (v .C) (v .Y) := congrArg Prod.fst eb
  rw [cy,cv] at b
  have a : effA d (x .C) (x .X) = effA d (u .C) (u .X) := congrArg Prod.fst ea
  obtain ⟨c,xx,yy⟩ := T_inj d hz a b
  have w : WK d x = WK d u := congrArg Prod.snd ea
  have k : x .K = u .K := congrArg Prod.snd w
  have z : effW d (x .C) (x .X) (x .Y) (x .K) =
      effW d (u .C) (u .X) (u .Y) (u .K) := congrArg Prod.fst w
  rw [c,xx,k] at z
  exact ⟨recover x u c (TY_inj d hz z) w,
    recover y v (cy.trans (c.trans cv.symm)) yy (congrArg Prod.snd eb)⟩

lemma fiber_bound (hz : IsZeroError d) (x : Input d) :
    let _ := d.instFinM
    size (WK d) x ≤ total (d.M .X) * total (d.M .Y) := by
  classical
  let _ := d.instFinM
  let p (y : Input d) := (y .X, y .Y)
  have inj : Set.InjOn p (cell (WK d) x) := by
    intro a ha b hb e
    have w := ((mem_cell _ _ _).1 ha).trans ((mem_cell _ _ _).1 hb).symm
    have k : a .K = b .K := congrArg Prod.snd w
    have z : effW d (a .C) (a .X) (a .Y) (a .K) =
        effW d (b .C) (b .X) (b .Y) (b .K) := congrArg Prod.fst w
    obtain ⟨ex,ey⟩ := Prod.mk.inj e
    rw [ex, ey, k] at z
    funext i
    cases i
    · exact TC_inj d hz z
    · exact ex
    · exact ey
    · exact k
  have bound := card_le_univ ((cell (WK d) x).image p)
  rw [card_image_of_injOn inj, Fintype.card_prod] at bound
  unfold size total
  exact_mod_cast bound

def H (e : Bottleneck) : ℝ := letI := d.instFinM; bits (word d e)
def sourceBits (i : Source) : ℝ := Real.logb ((2 : ℕ) : ℝ) (@Fintype.card (d.M i) (d.instFinM i) : ℝ)

lemma image_bound (e : Bottleneck) : H d e ≤ Real.logb 2 (bnImageCard d e) := by
  classical
  let _ := d.instFinM
  let _ := d.instNeM
  exact bits_le (word d e)

theorem entropy_converse (hz : IsZeroError d) :
    ((2 : ℕ) : ℝ) * (sourceBits d .C + sourceBits d .X + sourceBits d .Y) + ((3 : ℕ) : ℝ) * sourceBits d .K ≤
      H d .A + H d .B + ((2 : ℕ) : ℝ) * H d .U + H d .V + ((3 : ℕ) : ℝ) * H d .W := by
  classical
  let _ := d.instFinM
  let _ := d.instNeM
  let a := word d .A
  let b := word d .B
  let c (x : Input d) := x .C
  let k (x : Input d) := x .K
  let u := word d .U
  let v := word d .V
  let w := word d .W
  have hr := resample (AWK d) (BWK d) (CWK d) (WK d)
    (fun _ _ e => congrArg Prod.snd e) (fun _ _ e => congrArg Prod.snd e)
    (fun _ _ e => congrArg Prod.snd e) (separate d hz)
  have main := lower _ _ _ _ hr (fiber_bound d hz)
  have ha : bits (AWK d) ≤ H d .W + H d .A + H d .U :=
    bits_key w a u k (fun x y ew ea eu => LA_inj d hz
      (c₁ := x .C) (x₁ := x .X) (y₁ := x .Y)
      (c₂ := y .C) (x₂ := y .X) (y₂ := y .Y) ew ea eu)
  have hb : bits (BWK d) ≤ H d .W + H d .B + H d .U :=
    bits_key w b u k (fun x y ew eb eu => LB_inj d hz
      (c₁ := x .C) (x₁ := x .X) (y₁ := x .Y)
      (c₂ := y .C) (x₂ := y .X) (y₂ := y .Y) ew eb eu)
  have hc : bits (CWK d) ≤ H d .W + bits c + H d .V :=
    bits_key w c v k (fun x y ew ec ev => LC_inj d hz
      (x₁ := x .X) (y₁ := x .Y) (x₂ := y .X) (y₂ := y .Y) ew ec ev)
  have cc : bits c ≤ Real.logb 2 (@Fintype.card (d.M .C) (d.instFinM .C) : ℝ) := by
    apply (bits_le c).trans
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact Nat.cast_pos.mpr (card_pos.mpr (univ_nonempty.image c))
    · exact Nat.cast_le.mpr (card_le_univ _)
  have nt : total (Input d) =
      total (d.M .C) * total (d.M .X) * total (d.M .Y) * total (d.M .K) := by
    unfold total
    exact_mod_cast card_msg_prod d
  have p := tot_pos (Ω := d.M .C)
  have q := tot_pos (Ω := d.M .X)
  have r := tot_pos (Ω := d.M .Y)
  have t := tot_pos (Ω := d.M .K)
  rw [nt, Real.logb_mul (by positivity) t.ne', Real.logb_mul (by positivity) r.ne',
      Real.logb_mul p.ne' q.ne', Real.logb_mul q.ne' r.ne'] at main
  change 3 * (Real.logb 2 (@Fintype.card (d.M .C) (d.instFinM .C) : ℝ) +
      Real.logb 2 (@Fintype.card (d.M .X) (d.instFinM .X) : ℝ) +
      Real.logb 2 (@Fintype.card (d.M .Y) (d.instFinM .Y) : ℝ) +
      Real.logb 2 (@Fintype.card (d.M .K) (d.instFinM .K) : ℝ)) -
    (Real.logb 2 (@Fintype.card (d.M .X) (d.instFinM .X) : ℝ) +
      Real.logb 2 (@Fintype.card (d.M .Y) (d.instFinM .Y) : ℝ)) ≤ _ at main
  unfold sourceBits
  simp only [Nat.cast_ofNat]
  linarith only [main,ha,hb,hc,cc]

theorem log_counting_via_entropy (hz : IsZeroError d) :
    2 * (sourceBits d .C + sourceBits d .X + sourceBits d .Y) + 3 * sourceBits d .K ≤
      Real.logb 2 (bnImageCard d .A) + Real.logb 2 (bnImageCard d .B) +
      2 * Real.logb 2 (bnImageCard d .U) + Real.logb 2 (bnImageCard d .V) +
      3 * Real.logb 2 (bnImageCard d .W) := by
  have he := entropy_converse d hz
  simp only [Nat.cast_ofNat] at he
  linarith only [he, image_bound d .A, image_bound d .B,
    image_bound d .U, image_bound d .V, image_bound d .W]

end DirectedCoding.Entropy
