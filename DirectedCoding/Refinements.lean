module
public import DirectedCoding.JointModel
public import DirectedCoding.Network
@[expose] public section
namespace DirectedCoding
open DirectedCoding.Network.SpecDefs DirectedCoding.Network.EqualRateUnitEdge
open DirectedCoding.Network.HelperEdge DirectedCoding.Network.VanishingCode

noncomputable def split {n : ℕ} (ec : EqualRateCode n) : JointCode n :=
  let u := toUnitCode ec.toNetworkCode
  ⟨ec.Msg, ec.instFinMsg, ec.instNeMsg, u.Alp, u.instFinAlp, u.cap_ok, u.enc, u.dec⟩

def pack {n : ℕ} (uc : JointCode n) : EqualRateCode n :=
  let b := fromUnitCode uc.toUnitNetworkCode
  ⟨uc.Msg, uc.instFinMsg, uc.instNeMsg, b.Alp, b.instFinAlp, b.cap_ok, b.enc, b.dec⟩

theorem joint_zero : JointZeroRegion = EqualRateZeroRegion := by
  unfold JointZeroRegion EqualRateZeroRegion
  congr 1
  ext r
  constructor
  · rintro ⟨hr,n,hm,hp,c,hz,h⟩
    exact ⟨hr,n,hm,hp,fun k => pack (c k),
      fun k => isZeroError_fromUnitCode (c k).toUnitNetworkCode (hz k), h⟩
  · rintro ⟨hr,n,hm,hp,c,hz,h⟩
    exact ⟨hr,n,hm,hp,fun k => split (c k),
      fun k => isUnitZeroError_toUnitCode (c k).toNetworkCode (hz k), h⟩

theorem joint_van : JointVanRegion = EqualRateVanRegion := by
  unfold JointVanRegion EqualRateVanRegion
  congr 1
  ext r
  constructor
  · rintro ⟨hr,n,hm,hp,c,he,h⟩
    refine ⟨hr,n,hm,hp,fun k => pack (c k), ?_, h⟩
    change Filter.Tendsto (fun k => avgError (fromUnitCode (c k).toUnitNetworkCode)) _ _
    simpa only [avgError_fromUnitCode] using he
  · rintro ⟨hr,n,hm,hp,c,he,h⟩
    refine ⟨hr,n,hm,hp,fun k => split (c k), ?_, h⟩
    change Filter.Tendsto (fun k => unitAvgError (toUnitCode (c k).toNetworkCode)) _ _
    simpa only [unitAvgError_toUnitCode] using he

theorem joint_maxima : IsGreatest JointVanRegion 1 ∧ IsGreatest JointZeroRegion (167/168) := by
  rw [joint_zero, joint_van]
  exact ⟨isGreatest_equalRateVan, isGreatest_equalRateZero⟩

def indexed (n : ℕ) (I : Type) [Fintype I] (b : ℕ) (T : I → VecGF8 n) (H : I → SyndromeMatrix n) : Prop :=
  ∃ (cover : ∀ z : VecGF8 n, ∃ j : I, syndromeGoodOn (H j) (zeroSet (z + T j))),
    ∀ δ : ℝ, (b : ℝ) ≤ δ * ((n+1 : ℕ) : ℝ) →
    ∃ (size : Fintype.card I ≤ 2^12)
      (budget : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (δ * ((n+1 : ℕ) : ℝ))),
      let c := augIndexedFieldCode I size budget T H cover
      IsAugZeroError c ∧
      @Fintype.card (c.Alp .g_r) (c.instFinAlp .g_r) = 2 ^ b ∧
      ∀ s, @Fintype.card (c.M s) (c.instFinM s) = 2 ^ (n * srcCap s)

lemma indexed_of_cover {n b : ℕ} (I : Type) [Fintype I] (T : I → VecGF8 n) (H : I → SyndromeMatrix n)
    (h : Fintype.card I = 2^b) (hb : b ≤ 12)
    (cov : ∀ z : VecGF8 n, ∃ j : I, syndromeGoodOn (H j) (zeroSet (z + T j))) :
    indexed n I b T H := by
  refine ⟨cov, fun δ hd => ?_⟩
  have size : Fintype.card I ≤ 2^12 := h.le.trans (Nat.pow_le_pow_right (by norm_num) hb)
  have budget : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (δ * ((n+1 : ℕ) : ℝ)) := by
    rw [h, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
  exact ⟨size, budget, augIndexedFieldCode_isZeroError _ _ _ _ _ _, h, card_fieldMsgType n⟩

theorem fixed_matrix (n : ℕ) (hn : 0 < n) :
    ∃ (H : SyndromeMatrix n) (T : Fin 512 → VecGF8 n),
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) ∧
      indexed n (Fin 512) 9 T (fun _ => H) := by
  obtain ⟨H,h⟩ := lemSyndromeExistence_proof n hn
  obtain ⟨T,t⟩ := exists_shift_cover (Fin 512) (by norm_num) hn H h
  exact ⟨H,T,h,indexed_of_cover (Fin 512) T (fun _ => H) (by norm_num) (by norm_num) t⟩

theorem selected_matrix (n : ℕ) :
    ∃ F : GF8 × Fin 3 → SyndromeMatrix n,
      indexed n (Fin 32) 5 (fun j => shiftConst (fin32ToPair j).1) (fun j => F (fin32ToPair j)) := by
  obtain ⟨F,hF⟩ := exists_24_matrix_cover (n := n)
  refine ⟨F, indexed_of_cover _ _ _ (by norm_num) (by norm_num) ?_⟩
  intro z
  obtain ⟨a,ha⟩ := hF z
  exact ⟨pairToFin32 a, by rw [fin32ToPair_pairToFin32]; exact ha⟩


theorem joint_result : jointStmt := ⟨joint_zero, joint_van, joint_maxima⟩

/-- These quantified policies use the actual indexed encoder and all its
decoders. The matrix family, translations, and cover precede the capacity. -/
def policies : Prop :=
  (∀ n : ℕ, 0 < n → ∃ (H : SyndromeMatrix n) (T : Fin 512 → VecGF8 n),
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) ∧
      indexed n (Fin 512) 9 T (fun _ => H)) ∧
  (∀ n : ℕ, ∃ F : GF8 × Fin 3 → SyndromeMatrix n,
      indexed n (Fin 32) 5 (fun j => shiftConst (fin32ToPair j).1) (fun j => F (fin32ToPair j)))

theorem matrix_policies : policies := ⟨fixed_matrix, selected_matrix⟩

end DirectedCoding
