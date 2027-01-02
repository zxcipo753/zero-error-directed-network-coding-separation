module
public import DirectedCoding.Network.BinaryCodes

@[expose] public section
open DirectedCoding.Network.SpecDefs DirectedCoding.Network.GraphModel DirectedCoding.Network.BinaryCodes
namespace DirectedCoding.Binary

theorem append_pair {m k : ℕ} (a b c d : BV m) (u v : BV k) :
    bvAppend (a + b + (c + d)) (u + v) =
    bvAppend (a + c) u + bvAppend (b + d) v := by
  rw [bvAppend_add]
  congr 1
  ac_rfl


def word0A (P : BinZeroParams) (m : B0C P × B0X P × B0Y P × B0K P) : B0A P :=
  evalBn (b0Code P) (mkMsg (M := b0Msg P) m.1 m.2.1 m.2.2.1 m.2.2.2) .A

theorem word0A_add (P : BinZeroParams) (a b : B0C P × B0X P × B0Y P × B0K P) :
    word0A P (a+b) = word0A P a + word0A P b := by
  simp only [word0A, evalBn, b0Code, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk]

def word0B (P : BinZeroParams) (m : B0C P × B0X P × B0Y P × B0K P) : B0B P :=
  evalBn (b0Code P) (mkMsg (M := b0Msg P) m.1 m.2.1 m.2.2.1 m.2.2.2) .B

theorem word0B_add (P : BinZeroParams) (a b : B0C P × B0X P × B0Y P × B0K P) :
    word0B P (a+b) = word0B P a + word0B P b := by
  simp only [word0B, evalBn, b0Code, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk]

def word0U (P : BinZeroParams) (m : B0C P × B0X P × B0Y P × B0K P) : B0U P :=
  evalBn (b0Code P) (mkMsg (M := b0Msg P) m.1 m.2.1 m.2.2.1 m.2.2.2) .U

theorem word0U_add (P : BinZeroParams) (a b : B0C P × B0X P × B0Y P × B0K P) :
    word0U P (a+b) = word0U P a + word0U P b := by
  simp only [word0U, evalBn, b0Code, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, append_pair, bvCast_add, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ac_rfl

def word0V (P : BinZeroParams) (m : B0C P × B0X P × B0Y P × B0K P) : B0V P :=
  evalBn (b0Code P) (mkMsg (M := b0Msg P) m.1 m.2.1 m.2.2.1 m.2.2.2) .V

theorem word0V_add (P : BinZeroParams) (a b : B0C P × B0X P × B0Y P × B0K P) :
    word0V P (a+b) = word0V P a + word0V P b := by
  simp only [word0V, evalBn, b0Code, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ac_rfl

def word0W (P : BinZeroParams) (m : B0C P × B0X P × B0Y P × B0K P) : B0K P :=
  evalBn (b0Code P) (mkMsg (M := b0Msg P) m.1 m.2.1 m.2.2.1 m.2.2.2) .W

theorem word0W_add (P : BinZeroParams) (a b : B0C P × B0X P × B0Y P × B0K P) :
    word0W P (a+b) = word0W P a + word0W P b := by
  simp only [word0W, evalBn, b0Code, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ac_rfl

def word1A (m : B1C × B1X × B1Y × B1K) : B1A :=
  evalBn (codeK) (mkMsg (M := b1Msg) m.1 m.2.1 m.2.2.1 m.2.2.2) .A

theorem word1A_add (a b : B1C × B1X × B1Y × B1K) :
    word1A (a+b) = word1A a + word1A b := by
  simp only [word1A, evalBn, codeK, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk]

def word1B (m : B1C × B1X × B1Y × B1K) : B1B :=
  evalBn (codeK) (mkMsg (M := b1Msg) m.1 m.2.1 m.2.2.1 m.2.2.2) .B

theorem word1B_add (a b : B1C × B1X × B1Y × B1K) :
    word1B (a+b) = word1B a + word1B b := by
  simp only [word1B, evalBn, codeK, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk]

def word1U (m : B1C × B1X × B1Y × B1K) : B1U :=
  evalBn (codeK) (mkMsg (M := b1Msg) m.1 m.2.1 m.2.2.1 m.2.2.2) .U

theorem word1U_add (a b : B1C × B1X × B1Y × B1K) :
    word1U (a+b) = word1U a + word1U b := by
  simp only [word1U, evalBn, codeK, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ac_rfl

def word1V (m : B1C × B1X × B1Y × B1K) : B1V :=
  evalBn (codeK) (mkMsg (M := b1Msg) m.1 m.2.1 m.2.2.1 m.2.2.2) .V

theorem word1V_add (a b : B1C × B1X × B1Y × B1K) :
    word1V (a+b) = word1V a + word1V b := by
  simp only [word1V, evalBn, codeK, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ac_rfl

def word1W (m : B1C × B1X × B1Y × B1K) : B1W :=
  evalBn (codeK) (mkMsg (M := b1Msg) m.1 m.2.1 m.2.2.1 m.2.2.2) .W

theorem word1W_add (a b : B1C × B1X × B1Y × B1K) :
    word1W (a+b) = word1W a + word1W b := by
  simp only [word1W, evalBn, codeK, mkMsg, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ac_rfl
end DirectedCoding.Binary
