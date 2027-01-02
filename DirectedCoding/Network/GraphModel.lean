module

public import DirectedCoding.Network.SpecGate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DirectedCoding.Network.GraphModel

open DirectedCoding.Network.SpecDefs
open DirectedCoding.Network.SpecGate

/-!
# Section 2: DAG Structure, Individual Rate Bounds, and Derandomization
-/

lemma edge_layer_lt (e : Edge) : vertexLayer (edgeSrc e) < vertexLayer (edgeDst e) := by
  cases e <;> decide

lemma vertexLayer_le_three (v : Vertex) : vertexLayer v ≤ 3 := by
  cases v <;> simp [vertexLayer]

lemma dirPath_layer_add {u v : Vertex} {k : ℕ} (h : DirPath u v k) :
    vertexLayer u + k ≤ vertexLayer v := by
  induction h with
  | nil _ => simp
  | cons e hs hd _ ih =>
      have hlt := edge_layer_lt e
      subst hs; subst hd
      omega

lemma dirPath_le_three {u v : Vertex} {k : ℕ} (h : DirPath u v k) : k ≤ 3 := by
  have h1 := dirPath_layer_add h
  have h2 := vertexLayer_le_three v
  omega

lemma exists_dirPath_three : ∃ u v, DirPath u v 3 :=
  ⟨.src .C, .sink .T,
    .cons .sC_pA rfl rfl (.cons .bnA rfl rfl (.cons .qA_T rfl rfl (.nil _)))⟩

lemma card_source : Fintype.card Source = 4 := by
  rw [Fintype.card_congr Source.equivFin, Fintype.card_fin]

lemma card_bottleneck : Fintype.card Bottleneck = 5 := by
  rw [Fintype.card_congr Bottleneck.equivFin, Fintype.card_fin]

lemma card_sink : Fintype.card Sink = 7 := by
  rw [Fintype.card_congr Sink.equivFin, Fintype.card_fin]

lemma card_vertex : Fintype.card Vertex = 21 := by
  rw [Fintype.card_congr Vertex.equivSum]
  simp [Fintype.card_sum, card_source, card_bottleneck, card_sink]

lemma card_edge : Fintype.card Edge = 41 := by
  rw [Fintype.card_congr Edge.equivFin, Fintype.card_fin]

lemma sum_source {α : Type*} [AddCommMonoid α] (f : Source → α) :
    ∑ s : Source, f s = f .C + f .X + f .Y + f .K := by
  rw [← Equiv.sum_comp Source.equivFin.symm]
  simp [Fin.sum_univ_four, Source.equivFin, Source.ofFin, add_assoc]

lemma sum_edgeCap : ∑ e : Edge, edgeCap e = 804 := by
  rw [← Equiv.sum_comp Edge.equivFin.symm]
  decide

lemma F_lin_bVec : F_lin bVec = 168 := by
  unfold F_lin bVec
  rw [sum_source]
  simp [fWeight, srcCap]
  norm_num

theorem dagStructure_proof : dagStructureStmt :=
  ⟨card_vertex, card_edge, edge_layer_lt, fun _ _ _ h => dirPath_le_three h,
    exists_dirPath_three, sum_edgeCap, F_lin_bVec, rfl⟩

/-! ## Helper: Message Tuple Packaging -/

def mkMsg {M : Source → Type} (c : M .C) (x : M .X) (y : M .Y) (k : M .K) : ∀ s, M s
  | .C => c
  | .X => x
  | .Y => y
  | .K => k

def msgEquivProd (M : Source → Type) : (∀ s, M s) ≃ M .C × M .X × M .Y × M .K where
  toFun msg := (msg .C, msg .X, msg .Y, msg .K)
  invFun p := mkMsg p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv msg := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨c, x, y, k⟩; rfl

def msgEquivC (M : Source → Type) : (∀ s, M s) ≃ M .C × (M .X × M .Y × M .K) :=
  msgEquivProd M

def msgEquivX (M : Source → Type) : (∀ s, M s) ≃ M .X × (M .C × M .Y × M .K) where
  toFun msg := (msg .X, (msg .C, msg .Y, msg .K))
  invFun p := mkMsg p.2.1 p.1 p.2.2.1 p.2.2.2
  left_inv msg := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨x, c, y, k⟩; rfl

def msgEquivY (M : Source → Type) : (∀ s, M s) ≃ M .Y × (M .C × M .X × M .K) where
  toFun msg := (msg .Y, (msg .C, msg .X, msg .K))
  invFun p := mkMsg p.2.1 p.2.2.1 p.1 p.2.2.2
  left_inv msg := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨y, c, x, k⟩; rfl

def msgEquivK (M : Source → Type) : (∀ s, M s) ≃ M .K × (M .C × M .X × M .Y) where
  toFun msg := (msg .K, (msg .C, msg .X, msg .Y))
  invFun p := mkMsg p.2.1 p.2.2.1 p.2.2.2 p.1
  left_inv msg := by funext s; cases s <;> rfl
  right_inv p := by rcases p with ⟨k, c, x, y⟩; rfl

lemma card_msg_prod {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    Fintype.card (∀ s, code.M s) =
      Fintype.card (code.M .C) * Fintype.card (code.M .X) *
      Fintype.card (code.M .Y) * Fintype.card (code.M .K) := by
  dsimp only
  let _ := code.instFinM
  rw [Fintype.card_congr (msgEquivProd code.M)]
  simp [Fintype.card_prod, mul_assoc]

/-! ## Generic Bottleneck Counting Bound -/

lemma card_filter_le_mul_of_recover {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β → γ) (g : γ × β → α) (P : α × β → Prop) [DecidablePred P]
    (hrec : ∀ a b, P (a, b) → g (f (a, b), b) = a) :
    (Finset.univ.filter P).card ≤ Fintype.card β * Fintype.card γ := by
  classical
  calc (Finset.univ.filter P).card
      = ∑ p : α × β, if P p then 1 else 0 := by rw [Finset.card_filter]
    _ = ∑ b : β, ∑ a : α, if P (a, b) then 1 else 0 := by
        rw [Fintype.sum_prod_type_right]
    _ = ∑ b : β, (Finset.univ.filter (fun a => P (a, b))).card := by
        apply Finset.sum_congr rfl; intro b _; rw [Finset.card_filter]
    _ ≤ ∑ _b : β, Fintype.card γ := by
        apply Finset.sum_le_sum
        intro b _
        have hinj : Set.InjOn (fun a => f (a, b)) ↑(Finset.univ.filter (fun a => P (a, b))) := by
          intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          dsimp only at heq
          rw [← hrec a₁ b ha₁, ← hrec a₂ b ha₂, heq]
        calc (Finset.univ.filter (fun a => P (a, b))).card
            = ((Finset.univ.filter (fun a => P (a, b))).image (fun a => f (a, b))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card γ := rfl
    _ = Fintype.card β * Fintype.card γ := by simp

lemma one_sub_avgError_mul_card {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    let _ := Classical.decPred (codeError code)
    (1 - avgError code) * (Fintype.card (∀ s, code.M s) : ℝ) =
      ((Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card : ℝ) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instNeM
  let _ := Classical.decPred (codeError code)
  have hpos : (0 : ℝ) < (Fintype.card (∀ s, code.M s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ∀ s, code.M s)
  unfold avgError
  have hpart : (Finset.univ.filter (codeError code)).card +
      (Finset.univ.filter (fun msg => ¬ codeError code msg)).card =
      Fintype.card (∀ s, code.M s) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ msg : ∀ s, code.M s,
        (if codeError code msg then 1 else 0) + (if ¬ codeError code msg then 1 else 0) = 1 := by
      intro msg; by_cases h : codeError code msg <;> simp [h]
    simp_rw [h1]
    simp
  have hpartR : ((Finset.univ.filter (codeError code)).card : ℝ) +
      ((Finset.univ.filter (fun msg => ¬ codeError code msg)).card : ℝ) =
      (Fintype.card (∀ s, code.M s) : ℝ) := by exact_mod_cast hpart
  field_simp [ne_of_gt hpos]
  linarith

/-! ## Individual Rate Bounds for All Four Sources -/

lemma good_card_bound_X {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (codeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .Y) * Fintype.card (code.M .K) *
      Fintype.card (code.Alp .sX_pA) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (codeError code)
  let eX := msgEquivX code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .X × (code.M .C × code.M .Y × code.M .K) =>
        ¬ codeError code (eX.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eX msg) ?_ ?_ ?_
    · intro msg hmsg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
      simpa [eX] using hmsg
    · intro m₁ _ m₂ _ h; exact eX.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eX.symm p, by simp [hp], eX.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .X × (code.M .C × code.M .Y × code.M .K) → code.Alp .sX_pA :=
    fun p => code.enc .sX_pA p.1
  let g : code.Alp .sX_pA × (code.M .C × code.M .Y × code.M .K) → code.M .X :=
    fun ⟨w, c, y, _k⟩ =>
      let bnAVal : code.Alp .bnA := code.enc .bnA (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pA, _ => code.enc .sC_pA c
        | .sX_pA, _ => w)
      let bnBVal : code.Alp .bnB := code.enc .bnB (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pB, _ => code.enc .sC_pB c
        | .sY_pB, _ => code.enc .sY_pB y)
      (code.dec .T (fun ⟨e, he⟩ =>
        match e, he with
        | .qA_T, _ => code.enc .qA_T (fun ⟨e', he'⟩ => match e', he' with | .bnA, _ => bnAVal)
        | .qB_T, _ => code.enc .qB_T (fun ⟨e', he'⟩ => match e', he' with | .bnB, _ => bnBVal))).2.1
  have hrec : ∀ x b, ¬ codeError code (eX.symm (x, b)) → g (f (x, b), b) = x := by
    intro x ⟨c, y, k⟩ hok
    have hT : evalSink code .T (eX.symm (x, c, y, k)) = (c, x, y) := by
      by_contra hne
      exact hok ⟨.T, hne⟩
    have hEq : g (f (x, c, y, k), c, y, k) = (evalSink code .T (eX.symm (x, c, y, k))).2.1 := by
      dsimp only [g, f, evalSink]
      congr 3
      funext ⟨e, he⟩
      cases e <;> cases he <;> rfl
    rw [hEq, hT]
  have hle := card_filter_le_mul_of_recover f g
    (fun p : code.M .X × (code.M .C × code.M .Y × code.M .K) => ¬ codeError code (eX.symm p)) hrec
  simpa [Fintype.card_prod, mul_assoc] using hle

lemma good_card_bound_Y {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (codeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .X) * Fintype.card (code.M .K) *
      Fintype.card (code.Alp .sY_pB) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (codeError code)
  let eY := msgEquivY code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .Y × (code.M .C × code.M .X × code.M .K) =>
        ¬ codeError code (eY.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eY msg) ?_ ?_ ?_
    · intro msg hmsg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
      simpa [eY] using hmsg
    · intro m₁ _ m₂ _ h; exact eY.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eY.symm p, by simp [hp], eY.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .Y × (code.M .C × code.M .X × code.M .K) → code.Alp .sY_pB :=
    fun p => code.enc .sY_pB p.1
  let g : code.Alp .sY_pB × (code.M .C × code.M .X × code.M .K) → code.M .Y :=
    fun ⟨w, c, x, _k⟩ =>
      let bnAVal : code.Alp .bnA := code.enc .bnA (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pA, _ => code.enc .sC_pA c
        | .sX_pA, _ => code.enc .sX_pA x)
      let bnBVal : code.Alp .bnB := code.enc .bnB (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pB, _ => code.enc .sC_pB c
        | .sY_pB, _ => w)
      (code.dec .T (fun ⟨e, he⟩ =>
        match e, he with
        | .qA_T, _ => code.enc .qA_T (fun ⟨e', he'⟩ => match e', he' with | .bnA, _ => bnAVal)
        | .qB_T, _ => code.enc .qB_T (fun ⟨e', he'⟩ => match e', he' with | .bnB, _ => bnBVal))).2.2
  have hrec : ∀ y b, ¬ codeError code (eY.symm (y, b)) → g (f (y, b), b) = y := by
    intro y ⟨c, x, k⟩ hok
    have hT : evalSink code .T (eY.symm (y, c, x, k)) = (c, x, y) := by
      by_contra hne
      exact hok ⟨.T, hne⟩
    have hEq : g (f (y, c, x, k), c, x, k) = (evalSink code .T (eY.symm (y, c, x, k))).2.2 := by
      dsimp only [g, f, evalSink]
      congr 3
      funext ⟨e, he⟩
      cases e <;> cases he <;> rfl
    rw [hEq, hT]
  have hle := card_filter_le_mul_of_recover f g
    (fun p : code.M .Y × (code.M .C × code.M .X × code.M .K) => ¬ codeError code (eY.symm p)) hrec
  simpa [Fintype.card_prod, mul_assoc] using hle

lemma good_card_bound_C {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (codeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card ≤
      Fintype.card (code.M .X) * Fintype.card (code.M .Y) * Fintype.card (code.M .K) *
      Fintype.card (code.Alp .qW_TC) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (codeError code)
  let eC := msgEquivC code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .C × (code.M .X × code.M .Y × code.M .K) =>
        ¬ codeError code (eC.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eC msg) ?_ ?_ ?_
    · intro msg hmsg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
      simpa [eC] using hmsg
    · intro m₁ _ m₂ _ h; exact eC.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eC.symm p, by simp [hp], eC.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .C × (code.M .X × code.M .Y × code.M .K) → code.Alp .qW_TC :=
    fun p => evalEdge code (eC.symm p) .qW_TC
  let g : code.Alp .qW_TC × (code.M .X × code.M .Y × code.M .K) → code.M .C :=
    fun ⟨w, x, y, k⟩ =>
      code.dec .T_C (fun ⟨e, he⟩ =>
        match e, he with
        | .qW_TC, _ => w
        | .sX_TC, _ => code.enc .sX_TC x
        | .sY_TC, _ => code.enc .sY_TC y
        | .sK_TC, _ => code.enc .sK_TC k)
  have hrec : ∀ c b, ¬ codeError code (eC.symm (c, b)) → g (f (c, b), b) = c := by
    intro c ⟨x, y, k⟩ hok
    have hTC : evalSink code .T_C (eC.symm (c, x, y, k)) = c := by
      by_contra hne
      exact hok ⟨.T_C, hne⟩
    have hEq : g (f (c, x, y, k), x, y, k) = evalSink code .T_C (eC.symm (c, x, y, k)) := by
      dsimp only [g, f, evalSink]
      congr 1
      funext ⟨e, he⟩
      cases e <;> cases he <;> rfl
    rw [hEq, hTC]
  have hle := card_filter_le_mul_of_recover f g
    (fun p : code.M .C × (code.M .X × code.M .Y × code.M .K) => ¬ codeError code (eC.symm p)) hrec
  simpa [Fintype.card_prod, mul_assoc] using hle

lemma good_card_bound_K {n : ℕ} (code : NetworkCode n) :
    let _ := code.instFinM
    let _ := code.instFinAlp
    let _ := Classical.decPred (codeError code)
    (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card ≤
      Fintype.card (code.M .C) * Fintype.card (code.M .X) * Fintype.card (code.M .Y) *
      Fintype.card (code.Alp .qW_LA) := by
  dsimp only
  let _ := code.instFinM
  let _ := code.instFinAlp
  let _ := Classical.decPred (codeError code)
  let eK := msgEquivK code.M
  have hcard : (Finset.univ.filter (fun msg : ∀ s, code.M s => ¬ codeError code msg)).card =
      (Finset.univ.filter (fun p : code.M .K × (code.M .C × code.M .X × code.M .Y) =>
        ¬ codeError code (eK.symm p))).card := by
    refine Finset.card_bij (fun msg _ => eK msg) ?_ ?_ ?_
    · intro msg hmsg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmsg ⊢
      simpa [eK] using hmsg
    · intro m₁ _ m₂ _ h; exact eK.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨eK.symm p, by simp [hp], eK.apply_symm_apply p⟩
  rw [hcard]
  let f : code.M .K × (code.M .C × code.M .X × code.M .Y) → code.Alp .qW_LA :=
    fun p => evalEdge code (eK.symm p) .qW_LA
  let g : code.Alp .qW_LA × (code.M .C × code.M .X × code.M .Y) → code.M .K :=
    fun ⟨w, c, x, y⟩ =>
      let bnAVal : code.Alp .bnA := code.enc .bnA (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pA, _ => code.enc .sC_pA c
        | .sX_pA, _ => code.enc .sX_pA x)
      let bnUVal : code.Alp .bnU := code.enc .bnU (fun ⟨e, he⟩ =>
        match e, he with
        | .sC_pU, _ => code.enc .sC_pU c
        | .sX_pU, _ => code.enc .sX_pU x
        | .sY_pU, _ => code.enc .sY_pU y)
      code.dec .L_A (fun ⟨e, he⟩ =>
        match e, he with
        | .qW_LA, _ => w
        | .qA_LA, _ => code.enc .qA_LA (fun ⟨e', he'⟩ => match e', he' with | .bnA, _ => bnAVal)
        | .qU_LA, _ => code.enc .qU_LA (fun ⟨e', he'⟩ => match e', he' with | .bnU, _ => bnUVal))
  have hrec : ∀ k b, ¬ codeError code (eK.symm (k, b)) → g (f (k, b), b) = k := by
    intro k ⟨c, x, y⟩ hok
    have hLA : evalSink code .L_A (eK.symm (k, c, x, y)) = k := by
      by_contra hne
      exact hok ⟨.L_A, hne⟩
    have hEq : g (f (k, c, x, y), c, x, y) = evalSink code .L_A (eK.symm (k, c, x, y)) := by
      dsimp only [g, f, evalSink]
      congr 1
      funext ⟨e, he⟩
      cases e <;> cases he <;> rfl
    rw [hEq, hLA]
  have hle := card_filter_le_mul_of_recover f g
    (fun p : code.M .K × (code.M .C × code.M .X × code.M .Y) => ¬ codeError code (eK.symm p)) hrec
  simpa [Fintype.card_prod, mul_assoc] using hle

theorem individual_rate_bound (n : ℕ) (code : NetworkCode n) (_herr : avgError code < 1)
    (s : Source) :
    (1 - avgError code) * (@Fintype.card (code.M s) (code.instFinM s) : ℝ) ≤
      (2 : ℝ) ^ (n * srcCap s) := by
  let _ := code.instFinM
  let _ := code.instNeM
  let _ := code.instFinAlp
  let _ := Classical.decPred (codeError code)
  have hgood := one_sub_avgError_mul_card code
  have hprod := card_msg_prod code
  have hCpos : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) := by exact_mod_cast Fintype.card_pos (α := code.M .C)
  have hXpos : (0 : ℝ) < (Fintype.card (code.M .X) : ℝ) := by exact_mod_cast Fintype.card_pos (α := code.M .X)
  have hYpos : (0 : ℝ) < (Fintype.card (code.M .Y) : ℝ) := by exact_mod_cast Fintype.card_pos (α := code.M .Y)
  have hKpos : (0 : ℝ) < (Fintype.card (code.M .K) : ℝ) := by exact_mod_cast Fintype.card_pos (α := code.M .K)
  cases s with
  | C =>
      have h1 : ((Finset.univ.filter (fun msg => ¬ codeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) * (2 : ℝ) ^ (n * srcCap .C) := by
        have hnat := le_trans (good_card_bound_C code)
          (Nat.mul_le_mul_left _ (code.cap_ok .qW_TC))
        exact_mod_cast hnat
      rw [← hgood, hprod] at h1
      push_cast at h1
      have hother : (0 : ℝ) < (Fintype.card (code.M .X) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) := by positivity
      nlinarith
  | X =>
      have h1 : ((Finset.univ.filter (fun msg => ¬ codeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) * (2 : ℝ) ^ (n * srcCap .X) := by
        have hnat := le_trans (good_card_bound_X code)
          (Nat.mul_le_mul_left _ (code.cap_ok .sX_pA))
        exact_mod_cast hnat
      rw [← hgood, hprod] at h1
      push_cast at h1
      have hother : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .Y) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) := by positivity
      nlinarith
  | Y =>
      have h1 : ((Finset.univ.filter (fun msg => ¬ codeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) * (2 : ℝ) ^ (n * srcCap .Y) := by
        have hnat := le_trans (good_card_bound_Y code)
          (Nat.mul_le_mul_left _ (code.cap_ok .sY_pB))
        exact_mod_cast hnat
      rw [← hgood, hprod] at h1
      push_cast at h1
      have hother : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) *
          (Fintype.card (code.M .K) : ℝ) := by positivity
      nlinarith
  | K =>
      have h1 : ((Finset.univ.filter (fun msg => ¬ codeError code msg)).card : ℝ) ≤
          (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) *
          (Fintype.card (code.M .Y) : ℝ) * (2 : ℝ) ^ (n * srcCap .K) := by
        have hnat := le_trans (good_card_bound_K code)
          (Nat.mul_le_mul_left _ (code.cap_ok .qW_LA))
        exact_mod_cast hnat
      rw [← hgood, hprod] at h1
      push_cast at h1
      have hother : (0 : ℝ) < (Fintype.card (code.M .C) : ℝ) * (Fintype.card (code.M .X) : ℝ) *
          (Fintype.card (code.M .Y) : ℝ) := by positivity
      nlinarith

/-! ## Derandomization of Finite Randomized Codes -/

lemma avgError_nonneg {n : ℕ} (code : NetworkCode n) : 0 ≤ avgError code := by
  unfold avgError
  positivity

lemma isZeroError_of_avgError_eq_zero {n : ℕ} (code : NetworkCode n) (h : avgError code = 0) :
    IsZeroError code := by
  let _ := code.instFinM
  let _ := code.instNeM
  let _ := Classical.decPred (codeError code)
  unfold avgError at h
  have hpos : (0 : ℝ) < (Fintype.card (∀ s, code.M s) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ∀ s, code.M s)
  have hnum : ((Finset.univ.filter (codeError code)).card : ℝ) = 0 := by
    exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hpos)
  have hcard : (Finset.univ.filter (codeError code)).card = 0 := by exact_mod_cast hnum
  have hempty : Finset.univ.filter (codeError code) = ∅ := Finset.card_eq_zero.mp hcard
  intro msg herr
  have hmem : msg ∈ Finset.univ.filter (codeError code) := by simp [herr]
  rw [hempty] at hmem
  exact Finset.notMem_empty msg hmem

lemma avgError_eq_zero_of_isZeroError {n : ℕ} (code : NetworkCode n) (h : IsZeroError code) :
    avgError code = 0 := by
  let _ := code.instFinM
  let _ := Classical.decPred (codeError code)
  unfold avgError
  have hempty : Finset.univ.filter (codeError code) = ∅ := by
    ext msg
    simp [h msg]
  simp [hempty]

theorem rand_derandomize_avg (n : ℕ) (rcode : RandomizedNetworkCode n) :
    ∃ ω : rcode.Coin, avgError (rcode.codeOf ω) ≤ randAvgError rcode := by
  let _ : Fintype rcode.Coin := rcode.instFinCoin
  by_contra hno
  push Not at hno
  have hexpos : ∃ ω₀ : rcode.Coin, 0 < rcode.prob ω₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ ω : rcode.Coin, rcode.prob ω = 0 :=
      Finset.sum_eq_zero (fun ω _ => le_antisymm (hall ω) (rcode.prob_nonneg ω))
    have hsum := rcode.prob_sum
    linarith
  rcases hexpos with ⟨ω₀, hω₀⟩
  have hlt : ∑ ω : rcode.Coin, rcode.prob ω * randAvgError rcode <
      ∑ ω : rcode.Coin, rcode.prob ω * avgError (rcode.codeOf ω) := by
    apply Finset.sum_lt_sum
    · intro ω _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hno ω)) (rcode.prob_nonneg ω)
    · exact ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno ω₀) hω₀⟩
  rw [← Finset.sum_mul, rcode.prob_sum, one_mul] at hlt
  exact lt_irrefl _ hlt

theorem rand_derandomize_zero (n : ℕ) (rcode : RandomizedNetworkCode n)
    (h0 : randAvgError rcode = 0) :
    ∃ ω : rcode.Coin, IsZeroError (rcode.codeOf ω) := by
  rcases rand_derandomize_avg n rcode with ⟨ω, hω⟩
  rw [h0] at hω
  exact ⟨ω, isZeroError_of_avgError_eq_zero _ (le_antisymm hω (avgError_nonneg _))⟩

/-! ## Converse Inclusion $\mathcal{R}_{\mathrm{van}} \subseteq B_*$ -/

lemma isClosed_boxB : IsClosed BoxB := by
  have hEq : BoxB = ⋂ s : Source, {r : Source → ℝ | 0 ≤ r s} ∩ {r : Source → ℝ | r s ≤ bVec s} := by
    ext r
    simp [BoxB]
  rw [hEq]
  refine isClosed_iInter (fun s => IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const (continuous_apply s)
  · exact isClosed_le (continuous_apply s) continuous_const

lemma supportedVanishing_subset_boxB : {r | IsSupportedVanishingError r} ⊆ BoxB := by
  intro r ⟨hnonneg, n, hmono, hpos, codes, htend, hrate⟩ s
  refine ⟨hnonneg s, ?_⟩
  by_contra hgt
  push Not at hgt
  set δ := (r s - bVec s) / 3 with hδ_def
  have hδ : 0 < δ := by linarith
  rcases hrate s δ hδ with ⟨K₁, hK₁⟩
  have hev_err : ∃ K₂, ∀ k ≥ K₂, avgError (codes k) < 1 / 2 :=
    Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds (by norm_num)))
  rcases hev_err with ⟨K₂, hK₂⟩
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (1 / δ)
  let k := max (max K₁ K₂) K₃
  have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk3 : K₃ ≤ k := le_max_right _ _
  have hnk_ge : k ≤ n k := hmono.id_le k
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hpos k
  have herr_half : avgError (codes k) < 1 / 2 := hK₂ k hk2
  have hbd := individual_rate_bound (n k) (codes k) (by linarith) s
  have hN_le : (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ) ≤
      (2 : ℝ) ^ (n k * srcCap s + 1) := by
    have h1 : (1 / 2 : ℝ) * (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ) ≤
        (2 : ℝ) ^ (n k * srcCap s) := by
      have hcard_nonneg : (0 : ℝ) ≤ (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ) :=
        Nat.cast_nonneg _
      nlinarith
    rw [pow_succ]
    linarith
  have hN_pos : (0 : ℝ) < (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ) := by
    let _ := (codes k).instFinM s
    let _ := (codes k).instNeM s
    exact_mod_cast Fintype.card_pos (α := (codes k).M s)
  have hlog : Real.logb 2 (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ) ≤
      ((n k * srcCap s + 1 : ℕ) : ℝ) := by
    calc Real.logb 2 (@Fintype.card ((codes k).M s) ((codes k).instFinM s) : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (n k * srcCap s + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le
      _ = ((n k * srcCap s + 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hrate_ub : codeRate (n k) (codes k) s ≤ bVec s + 1 / (n k : ℝ) := by
    unfold codeRate bVec
    rw [Nat.cast_ofNat, div_le_iff₀ hnk_pos]
    push_cast at hlog
    have : ((srcCap s : ℝ) + 1 / (n k : ℝ)) * (n k : ℝ) = (n k : ℝ) * (srcCap s : ℝ) + 1 := by
      field_simp [ne_of_gt hnk_pos]
    linarith
  have hinv : 1 / (n k : ℝ) < δ := by
    have hlt1 : (1 / δ) < (n k : ℝ) := by
      have hle : (K₃ : ℝ) ≤ (n k : ℝ) := by exact_mod_cast le_trans hk3 hnk_ge
      linarith
    rw [div_lt_iff₀ hnk_pos]
    have hlt2 : 1 < δ * (n k : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt1 hδ
      field_simp [ne_of_gt hδ] at this
      linarith
    linarith
  have hlb := hK₁ k hk1
  linarith

theorem vanishingErrorRegion_subset_boxB : VanishingErrorRegion ⊆ BoxB :=
  closure_minimal supportedVanishing_subset_boxB isClosed_boxB

theorem individualRateBounds_proof : individualRateBoundsStmt :=
  ⟨individual_rate_bound, rand_derandomize_avg, rand_derandomize_zero,
    vanishingErrorRegion_subset_boxB⟩

end DirectedCoding.Network.GraphModel
