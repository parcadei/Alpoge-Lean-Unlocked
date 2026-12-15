import P.ExistsSpanningMatrixDecomposition_M14985
import P.ExistsIndependentTestColumns_M22484

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module Matrix w_arith.V.EffectiveForm_1
open Fintype (card)

namespace absolute_value_growth_of_local_condition

variable {F : Type} [Field F]

def independent_derivation_criterion {σ X κ : Type} {s r : ℕ} (A : Matrix (Fin s) (σ ⊕ X) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) :
    Matrix (Fin s ⊕ κ) σ F :=
  Matrix.of (Sum.elim (fun a => A.submatrix id Sum.inl a) fun c => Γ (g c))

def augmented_block_matrix_1 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (y : κ → Fin s → F) : Matrix (Fin s ⊕ κ) X F :=
  (Matrix.fromBlocks 1 0 (Matrix.of fun c => y c ᵥ* D⁻¹) 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
    ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)

section exists_complementary_rank_minor
variable {σ ι κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} (V : Matrix σ (σ ⊕ ι) F)
  (A : Matrix (Fin s) (σ ⊕ ι) F) (Γ : Matrix (Fin r) σ F) (g : κ → Fin r) (D : Matrix (Fin s) (Fin s) F)
  (y : κ → Fin s → F)

theorem block_matrix_apply_inl (hA : A = A.submatrix id Sum.inl * V) (a : Fin s) :
    augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) D y (.inl a) = (D * A) a := by
  have h : (independent_derivation_criterion A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  rw [augmented_block_matrix_1, lower_block_shear_apply_left, h, ← hA]

theorem block_matrix_apply_inr (hA : A = A.submatrix id Sum.inl * V) (hD : D.det ≠ 0) (c : κ) :
    augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) D y (.inr c) = (Γ * V) (g c) + y c ᵥ* A := by
  have h : (independent_derivation_criterion A Γ g).submatrix Sum.inl id = A.submatrix id Sum.inl := by
    ext a i
    rfl
  have h2 : (independent_derivation_criterion A Γ g * V) (.inr c) = (Γ * V) (g c) := by
    ext l
    simp [independent_derivation_criterion, Matrix.mul_apply]
  rw [augmented_block_matrix_1, lower_block_shear_apply_right, h, ← hA, h2]
  show (Γ * V) (g c) + (y c ᵥ* D⁻¹) ᵥ* (D * A) = _
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD.isUnit, Matrix.one_mul]

end exists_complementary_rank_minor

theorem block_ratio_condition_of_summands {σ X κ : Type} {s : ℕ} (x : X → F) (R : Matrix (Fin s ⊕ κ) X F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) (P : Fin s ⊕ κ → F → Prop)
    (h1 : ∀ a t, P (.inl a) (R (.inl a) (I t) / x (I t))) (h2 : ∀ c t, P (.inr c) (R (.inr c) (I t) / x (I t))) :
    ∀ i t, P (e i) ((exists_independent_test_columns x R I).submatrix e id i t) := by
  intro i t
  show P (e i) (R (e i) (I t) / x (I t))
  generalize e i = j
  rcases j with a | c
  exacts [h1 a t, h2 c t]

theorem algebraic_independence_base_change_1 {σ X : Type} [Fintype σ] {s : ℕ} (V : Matrix σ X F) (A₀ : Matrix (Fin s) σ F)
    (B : Fin s → X) (hB : ((A₀ * V).submatrix id B).det ≠ 0) : LinearIndependent F fun a => A₀ a := by
  have h1 : LinearIndependent F fun a => (A₀ * V).submatrix id B a :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hB.isUnit)
  refine LinearIndependent.of_comp ((LinearMap.funLeft F F B).comp (Matrix.vecMulLinear V)) ?_
  convert h1 using 1
  funext a j
  simp [Matrix.vecMulLinear, LinearMap.funLeft, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem polynomial_identity_of_degree_bounds {X : Type} {s : ℕ} (A : Matrix (Fin s) X F) (B : Fin s → X)
    (hB : (A.submatrix id B).det ≠ 0) (ν : X → F) : ∃ y : Fin s → F, ∀ j, (ν + y ᵥ* A) (B j) = 0 := by
  refine ⟨-((ν ∘ B) ᵥ* (A.submatrix id B)⁻¹), fun j => ?_⟩
  have h : (ν ∘ B) ᵥ* (A.submatrix id B)⁻¹ ᵥ* A.submatrix id B = ν ∘ B := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB.isUnit, Matrix.vecMul_one]
  have h2 : ∀ z : Fin s → F, (z ᵥ* A) (B j) = (z ᵥ* A.submatrix id B) j := fun z => by
    simp [Matrix.vecMul, dotProduct]
  rw [Pi.add_apply, h2, Matrix.neg_vecMul, h]
  simp

theorem selected_coordinate_ne_zero_of_minor_ne_zero {σ X : Type} [Fintype σ] [DecidableEq σ] {x : X → F} {V : Matrix σ X F} {I : σ → X}
    (h : coordinate_minor x V I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold coordinate_minor
  exact Matrix.det_eq_zero_of_column_eq_zero t fun i => by simp [h0]

variable [NumberField F]

theorem log_product_formula_finite_support (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have wed_100 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have height_bound_prod := NumberField.prod_abs_eq_one hψ
  rw [hfin] at height_bound_prod
  have h := congrArg Real.log height_bound_prod
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (wed_100 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (wed_100 v) _).ne'

theorem log_abs_det_le_sum_log (w : FinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (R : ι → ℝ)
    (hR : ∀ i, 0 < R i) (h : ∀ i j, w (M i j) ≤ R i) (hM : M.det ≠ 0) :
    Real.log (w M.det) ≤ ∑ i, Real.log (R i) := by
  have h1 : w M.det ≤ ∏ i, R i :=
    valuation_det_le_prod_rows w.1 (fun x y => FinitePlace.add_le w x y) M R h
  rw [← Real.log_prod (fun i _ => (hR i).ne')]
  exact Real.log_le_log (FinitePlace.pos_iff.mpr hM) h1

omit [NumberField F] in
theorem log_abs_det_le (v : InfinitePlace F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (K : ℝ)
    (h : ∀ i j, v (M i j) ≤ Real.exp K) (hM : M.det ≠ 0) :
    Real.log (v M.det) ≤ Real.log (card ι).factorial + card ι * K := by
  have h1 : v M.det ≤ (card ι).factorial • Real.exp K ^ card ι := Matrix.det_le (abv := v.1) h
  rw [nsmul_eq_mul] at h1
  have hf : (0 : ℝ) < (card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 := Real.log_le_log (InfinitePlace.pos_iff.mpr hM) h1
  rwa [Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_exp] at h2

theorem finite_place_le_inv_mul (w : FinitePlace F) {c z : F} {R : ℝ} (hc : c ≠ 0) (h : w (c * z) ≤ R) :
    w z ≤ (w c)⁻¹ * R := by
  have hc' : 0 < w c := FinitePlace.pos_iff.mpr hc
  rw [map_mul] at h
  rw [inv_mul_eq_div, le_div_iff₀ hc', mul_comm]
  exact h


omit [NumberField F] in
theorem sum_injective_indicator_le {s : ℕ} (a₀ : Option (Fin s)) {L : ℝ} (hL : 0 ≤ L) :
    ∑ a : Fin s, (if some a = a₀ then L else 0) ≤ L := by
  rcases a₀ with _ | a₁
  · simpa using hL
  · rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb]) (by simp)]
    simp

section exists_finsupp_finite_place_exponents
variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s r : ℕ} {x : σ ⊕ ι → F}
  {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Γ : Matrix (Fin r) σ F} {g : κ → Fin r}
  {e : σ ≃ Fin s ⊕ κ} {C : Matrix (Fin s) (Fin s) F}

omit [NumberField F] in
theorem log_matrix_evaluation_bound (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((independent_derivation_criterion A Γ g).submatrix e id).det ≠ 0) (v : InfinitePlace F) {Λ Λ' : ℝ} (hΛ : 0 ≤ Λ)
    (h_loc_20888 : 0 ≤ Λ') (int_109 : ∀ a l, v ((C * A) a l / x l) ≤ Real.exp Λ')
    (h_loc_10644 : Med_100 x A (Γ * V) fun t => v t ≤ Real.exp Λ) {I : σ → σ ⊕ ι} (hI : coordinate_minor x V I ≠ 0) :
    Real.log (v (coordinate_minor x V I)) + Real.log (v (C.det * ((independent_derivation_criterion A Γ g).submatrix e id).det)) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') := by
  obtain ⟨B, hB, h_loc_10644⟩ := h_loc_10644
  choose y hy using fun c => polynomial_identity_of_degree_bounds A B hB ((Γ * V) (g c))
  have hM := block_matrix_selection x V (independent_derivation_criterion A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id).det = _ at hM
  have hb : ∀ i t, v ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id i t) ≤ Real.exp (Λ + Λ') := by
    refine fun i t => block_ratio_condition_of_summands x _ e I (fun _ z => v z ≤ Real.exp (Λ + Λ')) (fun a t => ?_) (fun c t => ?_) i t
    · rw [block_matrix_apply_inl V A Γ g C y hA]
      exact (int_109 a (I t)).trans (Real.exp_le_exp.mpr (by linarith))
    · rw [block_matrix_apply_inr V A Γ g C y hA hC]
      exact (h_loc_10644 (g c) (y c) (hy c) (I t)).trans (Real.exp_le_exp.mpr (by linarith))
  have eva_108 : ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := log_abs_det_le v _ (Λ + Λ') hb eva_108
  rw [hM, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (InfinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem reduced_period_matrix_denominator_bound (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((independent_derivation_criterion A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {N : ℕ} (hN : (N : F) ≠ 0) {m : F}
    (hm : m ≠ 0) (int_109 : ∀ a l, w (N * ((C * A) a l / x l)) ≤ 1) (h_loc_10644 : Med_100 x A (Γ * V) fun t => w (m * t) ≤ 1)
    {I : σ → σ ⊕ ι} (hI : coordinate_minor x V I ≠ 0) :
    Real.log (w (coordinate_minor x V I)) + Real.log (w (C.det * ((independent_derivation_criterion A Γ g).submatrix e id).det)) ≤
      -(s * Real.log (w (N : F))) - card κ * Real.log (w m) := by
  obtain ⟨B, hB, h_loc_10644⟩ := h_loc_10644
  choose y hy using fun c => polynomial_identity_of_degree_bounds A B hB ((Γ * V) (g c))
  have hM := block_matrix_selection x V (independent_derivation_criterion A Γ g) C (Matrix.of fun c => y c ᵥ* C⁻¹) e I
  change ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id).det = _ at hM
  have hN' : 0 < w (N : F) := FinitePlace.pos_iff.mpr hN
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have hb : ∀ i t, w ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id i t) ≤
      Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => block_ratio_condition_of_summands x _ e I (fun j z => w z ≤ Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [block_matrix_apply_inl V A Γ g C y hA]
      exact (finite_place_le_inv_mul w hN (int_109 a (I t))).trans_eq (mul_one _)
    · simp only [Sum.elim_inr]
      rw [block_matrix_apply_inr V A Γ g C y hA hC]
      exact (finite_place_le_inv_mul w hm (h_loc_10644 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have eva_108 : ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) C y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero hC hT) hI
  have h := log_abs_det_le_sum_log w _ _ (fun i => by rcases e i with a | c <;> simp [hN', hm']) hb eva_108
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun _ => (w (N : F))⁻¹) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [hM, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne'
    (FinitePlace.pos_iff.mpr hI).ne'] at h
  linarith

theorem reduced_period_matrix_scaling (hA : A = A.submatrix id Sum.inl * V) (hC : C.det ≠ 0)
    (hT : ((independent_derivation_criterion A Γ g).submatrix e id).det ≠ 0) (w : FinitePlace F) {m : F} (hm : m ≠ 0)
    (h_loc_10644 : Med_100 x A (Γ * V) fun t => w (m * t) ≤ 1) {q : ℕ} (hq : (q : F) ≠ 0) {iterated_twisted_derivation ScaledAdjointPair_1 : ℝ} (h_le_1960 : 1 ≤ iterated_twisted_derivation)
    (h_loc_3603 : Real.log (w (q : F))⁻¹ = ScaledAdjointPair_1) (h_loc_21562 : Real.log iterated_twisted_derivation ≤ ScaledAdjointPair_1) (hlt : ∀ z : F, w z < 1 → w z ≤ iterated_twisted_derivation⁻¹)
    {U : Matrix (Fin s) (Fin s) F} {a₀ : Option (Fin s)} (hU : w U.det = 1)
    (hb : ∀ a l, (some a ≠ a₀ → w ((U * (C * A)) a l / x l) ≤ 1) ∧ w (q * ((U * (C * A)) a l / x l)) ≤ 1 ∧
      (w (x l) = 1 → w (q * ((U * (C * A)) a l / x l)) < 1))
    {I : σ → σ ⊕ ι} (hI : coordinate_minor x V I ≠ 0) :
    Real.log (w (coordinate_minor x V I)) + Real.log (w (C.det * ((independent_derivation_criterion A Γ g).submatrix e id).det)) -
      (if ∃ t, w (x (I t)) ≠ 1 then Real.log iterated_twisted_derivation else 0) ≤ -(card κ * Real.log (w m)) + (ScaledAdjointPair_1 - Real.log iterated_twisted_derivation) := by
  obtain ⟨B, hB, h_loc_10644⟩ := h_loc_10644
  choose y hy using fun c => polynomial_identity_of_degree_bounds A B hB ((Γ * V) (g c))
  have h_loc_10578 : U.det ≠ 0 := fun h => by simp [h] at hU
  have h_ne_zero_1173 : (U * C).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero h_loc_10578 hC
  have hM := block_matrix_selection x V (independent_derivation_criterion A Γ g) (U * C) (Matrix.of fun c => y c ᵥ* (U * C)⁻¹) e I
  change ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) (U * C) y) I).submatrix e id).det = _ at hM
  have hq' : 0 < w (q : F) := FinitePlace.pos_iff.mpr hq
  have hm' : 0 < w m := FinitePlace.pos_iff.mpr hm
  have h_lt_347 : 0 < iterated_twisted_derivation := by linarith
  have hb' : ∀ i t, w ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) (U * C) y) I).submatrix e id i t) ≤
      Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then iterated_twisted_derivation⁻¹ else 1) else 1)
        (fun _ => (w m)⁻¹) (e i) := by
    refine fun i t => block_ratio_condition_of_summands x _ e I (fun j z => w z ≤ Sum.elim (fun a => if some a = a₀ then
      (w (q : F))⁻¹ * (if ∀ t, w (x (I t)) = 1 then iterated_twisted_derivation⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)
      (fun a t => ?_) (fun c t => ?_) i t
    · simp only [Sum.elim_inl]
      rw [block_matrix_apply_inl V A Γ g (U * C) y hA, Matrix.mul_assoc]
      obtain ⟨h1, h2, h3⟩ := hb a (I t)
      split_ifs with ha hu
      · exact finite_place_le_inv_mul w hq (hlt _ (h3 (hu t)))
      · exact (finite_place_le_inv_mul w hq h2)
      · exact h1 ha
    · simp only [Sum.elim_inr]
      rw [block_matrix_apply_inr V A Γ g (U * C) y hA h_ne_zero_1173]
      exact (finite_place_le_inv_mul w hm (h_loc_10644 (g c) (y c) (hy c) (I t))).trans_eq (mul_one _)
  have eva_108 : ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) (U * C) y) I).submatrix e id).det ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero h_ne_zero_1173 hT) hI
  have hpos : ∀ i, 0 < Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then iterated_twisted_derivation⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) (e i) := by
    intro i
    rcases e i with a | c
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simpa using hm'
  have h := log_abs_det_le_sum_log w _ _ hpos hb' eva_108
  rw [Equiv.sum_comp e (fun j => Real.log (Sum.elim (fun a => if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then iterated_twisted_derivation⁻¹ else 1) else 1) (fun _ => (w m)⁻¹) j)),
    Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hw : w ((exists_independent_test_columns x (augmented_block_matrix_1 V (independent_derivation_criterion A Γ g) (U * C) y) I).submatrix e id).det =
      w (C.det * ((independent_derivation_criterion A Γ g).submatrix e id).det) * w (coordinate_minor x V I) := by
    rw [hM, Matrix.det_mul]
    simp only [map_mul, hU, one_mul]
  rw [hw, Real.log_mul (FinitePlace.pos_iff.mpr (mul_ne_zero hC hT)).ne' (FinitePlace.pos_iff.mpr hI).ne'] at h
  have h_le_2785 : 0 ≤ Real.log iterated_twisted_derivation := Real.log_nonneg h_le_1960
  have h_loc_4995 : ∀ a : Fin s, Real.log (if some a = a₀ then (w (q : F))⁻¹ *
      (if ∀ t, w (x (I t)) = 1 then iterated_twisted_derivation⁻¹ else 1) else 1) = if some a = a₀ then
        ScaledAdjointPair_1 + (if ∀ t, w (x (I t)) = 1 then -Real.log iterated_twisted_derivation else 0) else 0 := by
    intro a
    split_ifs with ha hu
    · rw [Real.log_mul (inv_pos.mpr hq').ne' (inv_pos.mpr h_lt_347).ne', h_loc_3603, Real.log_inv]
    · rw [mul_one, h_loc_3603, add_zero]
    · exact Real.log_one
  simp only [h_loc_4995] at h
  by_cases hu : ∀ t, w (x (I t)) = 1
  · have hs := sum_injective_indicator_le a₀ (L := ScaledAdjointPair_1 + -Real.log iterated_twisted_derivation) (by linarith)
    simp only [hu, implies_true, ↓reduceIte] at h hs
    have hex_100 : ¬ ∃ t, w (x (I t)) ≠ 1 := fun ⟨t, ht⟩ => ht (hu t)
    simp only [hex_100, ↓reduceIte]
    linarith
  · have hs := sum_injective_indicator_le a₀ (L := ScaledAdjointPair_1 + 0) (by linarith)
    simp only [hu, ↓reduceIte] at h hs
    have hex_100 : ∃ t, w (x (I t)) ≠ 1 := by
      by_contra h'
      push Not at h'
      exact hu h'
    simp only [hex_100, ↓reduceIte]
    linarith

end exists_finsupp_finite_place_exponents

end absolute_value_growth_of_local_condition

open absolute_value_growth_of_local_condition in
theorem linear_independence_matrix_criterion_1 : absolute_value_growth_of_local_condition := by
  intro exists_finsupp_finite_place_exponents F σ ι _ _ _ _ _ s N Λ Λ' x V A C hN hΛ h_loc_20888 hA hC hcomp h_loc_23654 a b ha hb
  obtain ⟨r, Γ, m, hlo_136, hm0, h_mem_286, h_loc_863, h_arg_9405⟩ := hcomp
  obtain ⟨h_arg_1826, h_finite_104⟩ := h_loc_23654
  obtain ⟨h_le_4971, nhds_within_eq_of_generation_bounds, hw, hD⟩ := exists_finsupp_finite_place_exponents F
  have hli : LinearIndependent F fun a => A.submatrix id Sum.inl a := by
    obtain ⟨B, hB, -⟩ := h_arg_9405 (Classical.arbitrary _)
    rw [hA] at hB
    exact algebraic_independence_base_change_1 V _ B hB
  obtain ⟨κ, _, _, g, e, hT⟩ := exists_spanning_matrix_decomposition (A.submatrix id Sum.inl) Γ hli hlo_136
  change ((independent_derivation_criterion A Γ g).submatrix e id).det ≠ 0 at hT
  obtain ⟨ψ, h_loc_18013⟩ : ∃ ψ, ψ = C.det * ((independent_derivation_criterion A Γ g).submatrix e id).det := ⟨_, rfl⟩
  have hψ : ψ ≠ 0 := h_loc_18013 ▸ mul_ne_zero hC hT
  have hm : (m : F) ≠ 0 := by simpa using hm0
  have lie_103 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hcard : (card σ : ℝ) = s + card κ := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hfin : ((Function.mulSupport fun w : FinitePlace F => w ψ) ∪
      (Function.mulSupport fun w : FinitePlace F => w (N : F)) ∪
      (Function.mulSupport fun w : FinitePlace F => w (m : F)) ∪
      ⋃ I : {I : σ → σ ⊕ ι // coordinate_minor x V I ≠ 0},
        ((Function.mulSupport fun w : FinitePlace F => w (coordinate_minor x V I.1)) ∪
          ⋃ t, Function.mulSupport fun w : FinitePlace F => w (x (I.1 t)))).Finite :=
    (((FinitePlace.hasFiniteMulSupport hψ).union (FinitePlace.hasFiniteMulSupport lie_103)).union
      (FinitePlace.hasFiniteMulSupport hm)).union (Set.finite_iUnion fun I =>
        (FinitePlace.hasFiniteMulSupport I.2).union
          (Set.finite_iUnion fun t => FinitePlace.hasFiniteMulSupport (selected_coordinate_ne_zero_of_minor_ne_zero I.2 t)))
  have hout : ∀ w, w ∉ hfin.toFinset → w ψ = 1 ∧ w (N : F) = 1 ∧ w (m : F) = 1 ∧
      ∀ I, coordinate_minor x V I ≠ 0 → w (coordinate_minor x V I) = 1 ∧ ∀ t, w (x (I t)) = 1 := by
    intro w hw'
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw'
    exact ⟨hw'.1.1.1, hw'.1.1.2, hw'.1.2, fun I hI => ⟨(hw'.2 ⟨I, hI⟩).1, (hw'.2 ⟨I, hI⟩).2⟩⟩
  unfold w_arith.V.adelic_height
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw'
    by_contra h_loc_23872
    obtain ⟨-, -, -, hj⟩ := hout w h_loc_23872
    apply hw'
    obtain ⟨h1, h2⟩ := hj (b w) (hb w)
    simp [h1, h2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (coordinate_minor x V (a v))) ≤
      Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ) := by
    intro v
    have h := log_matrix_evaluation_bound hA hC hT v hΛ h_loc_20888 (h_arg_1826 v) (h_arg_9405 v) (ha v)
    rw [← h_loc_18013] at h
    linarith
  have h_loc_20254 : ∀ w : FinitePlace F, Real.log (w (coordinate_minor x V (b w))) -
      (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      -Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
        (if w (N : F) = 1 then nhds_within_eq_of_generation_bounds w * Real.log (h_le_4971 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
          else 0) := by
    intro w
    obtain ⟨hnpos, com_102, hnorm, hlt⟩ := hw w
    have h_loc_2768 : (1 : ℝ) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact w.maximalIdeal.ne_bot
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    by_cases h_le_5601 : w (N : F) = 1
    · have := Fact.mk (h_le_4971 w).2
      have hq : ((h_le_4971 w : ℕ) : F) ≠ 0 := by exact_mod_cast (h_le_4971 w).2.ne_zero
      have hwq : w ((h_le_4971 w : ℕ) : F) = (((h_le_4971 w : ℕ) : ℝ)⁻¹) ^ nhds_within_eq_of_generation_bounds w := by
        have h := com_102 ((h_le_4971 w : ℕ) : ℚ)
        rw [Rat.cast_natCast] at h
        rw [h, padicNorm.padicNorm_p_of_prime]
        push_cast
        rfl
      have tangent_size_one_of_height_axioms : (1 : ℝ) < ((h_le_4971 w : ℕ) : ℝ) := by exact_mod_cast (h_le_4971 w).2.one_lt
      have h_lt_299 : w ((h_le_4971 w : ℕ) : F) < 1 := by
        rw [hwq]
        exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ tangent_size_one_of_height_axioms) hnpos.ne'
      obtain ⟨U, a₀, hU, h_subset_15⟩ := (h_finite_104 w).2 h_le_5601 (h_le_4971 w) (h_le_4971 w).2 h_lt_299
      have h_loc_3603 : Real.log (w ((h_le_4971 w : ℕ) : F))⁻¹ = nhds_within_eq_of_generation_bounds w * Real.log (h_le_4971 w : ℕ) := by
        rw [hwq, ← inv_pow, inv_inv, Real.log_pow]
      have h_loc_21562 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ nhds_within_eq_of_generation_bounds w * Real.log (h_le_4971 w : ℕ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by linarith) (by exact_mod_cast hnorm)
      have h := reduced_period_matrix_scaling hA hC hT w hm (h_loc_863 w) hq h_loc_2768 h_loc_3603 h_loc_21562 hlt hU h_subset_15 (hb w)
      rw [← h_loc_18013] at h
      simp only [h_le_5601, ↓reduceIte, Real.log_one]
      linarith
    · have h := reduced_period_matrix_denominator_bound hA hC hT w lie_103 hm ((h_finite_104 w).1 h_le_5601) (h_loc_863 w) (hb w)
      rw [← h_loc_18013] at h
      have hex_100 : 0 ≤ (if ∃ i, w (x (b w i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact Real.log_nonneg h_loc_2768
        · exact le_rfl
      simp only [h_le_5601, ↓reduceIte]
      linarith
  set S := hfin.toFinset
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_loc_4341 := log_product_formula_finite_support ψ hψ S fun w hw' => (hout w hw').1
  have h_loc_6042 := log_product_formula_finite_support (N : F) lie_103 S fun w hw' => (hout w hw').2.1
  have projection_intertwines_matrix := log_product_formula_finite_support (m : F) hm S fun w hw' => (hout w hw').2.2.1
  simp only [InfinitePlace.map_natCast] at h_loc_6042
  rw [← Finset.sum_mul, h_loc_2456] at h_loc_6042
  have h_cont_63 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) ≤ finrank ℚ F * Λ := by
    rw [← h_loc_2456, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 : v (m : F) ≤ max 1 (house (m : F)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact norm_embedding_le_house _ _
    exact (Real.log_le_log (InfinitePlace.pos_iff.mpr hm) h1).trans h_mem_286
  have h_mem_2232 := hD (S.filter fun w => w (N : F) = 1)
  rw [Finset.sum_filter] at h_mem_2232
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (coordinate_minor x V (a v))) ≤
      finrank ℚ F * (Real.log (card σ).factorial + card σ * (Λ + Λ')) -
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log (card σ).factorial + card σ * (Λ + Λ') - Real.log (v ψ)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ S) => h_loc_20254 w
  have h3 : ∑ w ∈ S, (-Real.log (w ψ) - s * Real.log (w (N : F)) - card κ * Real.log (w (m : F)) +
      (if w (N : F) = 1 then nhds_within_eq_of_generation_bounds w * Real.log (h_le_4971 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        else 0)) = -∑ w ∈ S, Real.log (w ψ) - s * ∑ w ∈ S, Real.log (w (N : F)) -
      card κ * ∑ w ∈ S, Real.log (w (m : F)) + ∑ w ∈ S, (if w (N : F) = 1 then
        nhds_within_eq_of_generation_bounds w * Real.log (h_le_4971 w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have h_le_5243 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_le_5527 : Real.log (card σ).factorial ≤ card σ * card σ := by
    rcases Nat.eq_zero_or_pos (card σ) with h0 | hpos
    · simp [h0]
    · have hle : ((card σ).factorial : ℝ) ≤ (card σ : ℝ) ^ card σ := by
        exact_mod_cast Nat.factorial_le_pow (card σ)
      calc Real.log (card σ).factorial ≤ Real.log ((card σ : ℝ) ^ card σ) :=
            Real.log_le_log (by positivity) hle
        _ = card σ * Real.log (card σ) := Real.log_pow _ _
        _ ≤ card σ * card σ := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (Nat.cast_nonneg _)
  have hsN : (s : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(s * (finrank ℚ F * Real.log N)) := by
    rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
    ring
  have global_bound_of_local_estimates_1 : (card κ : ℝ) * ∑ w ∈ S, Real.log (w (m : F)) ≥ -(card κ * (finrank ℚ F * Λ)) := by
    rw [show ∑ w ∈ S, Real.log (w (m : F)) = -∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (m : F)) by
      linarith]
    nlinarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hs : (s : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) (card κ)]
  have hk : (card κ : ℝ) ≤ card σ := by rw [hcard]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have e1 : (finrank ℚ F : ℝ) * Real.log (card σ).factorial ≤ finrank ℚ F * (card σ * card σ) :=
    mul_le_mul_of_nonneg_left h_le_5527 hd
  have e2 : (s : ℝ) * (finrank ℚ F * Real.log N) ≤ card σ * (finrank ℚ F * Real.log N) :=
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd h_le_5243)
  have spe_100 : (card κ : ℝ) * (finrank ℚ F * Λ) ≤ card σ * (finrank ℚ F * Λ) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hd hΛ)
  have h4 := add_le_add h1 (h2.trans_eq h3)
  refine le_trans (le_of_eq ?_) (h4.trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · linarith

end w_arith.V.number_field_polynomial_2
