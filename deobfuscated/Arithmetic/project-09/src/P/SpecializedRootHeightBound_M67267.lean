import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open NumberField Height MvPolynomial Module

def succ_mul_pow_self (r n : ℕ) : ℕ := ((r + 1) * n) ^ r

def bivariate_degree (r n : ℕ) : ℕ := (r + 1) * n * succ_mul_pow_self r n

def right_coordinate_count (r n : ℕ) : ℕ := (bivariate_degree r n + 1) ^ r

def arithmetic_polynomial_degree_bound_1 (n : ℕ) : ℕ := n * (n + 1) ^ n

def absolute_value_count_bound (r n : ℕ) : ℕ :=
  right_coordinate_count r n ^ right_coordinate_count r n * ((n + 1) ^ r * arithmetic_polynomial_degree_bound_1 n) ^ (r * succ_mul_pow_self r n * right_coordinate_count r n)

def scaled_arithmetic_coordinate_count (r n : ℕ) : ℕ := n * r * succ_mul_pow_self r n * right_coordinate_count r n

def mv_polynomial_coefficient_matrix {F : Type} [Field F] {r : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (D M : ℕ) :
    Matrix (Fin r → Fin (M + 1)) ((Fin r → Fin (D + 1)) × Fin (D + 1)) F :=
  Matrix.of fun γ col => ((∏ i, f i ^ (col.1 i : ℕ)) * X j ^ (col.2 : ℕ)).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))

def specialized_coordinate_polynomial_1 {κ τ F : Type} [Field F] [DecidableEq τ] {r : ℕ} (c : κ → F) (s : τ) (e : Fin r ≃ {t // t ≠ s})
    (R : κ ⊕ τ → MvPolynomial (κ ⊕ τ) ℤ) (i : Fin r) : MvPolynomial (Fin r) F :=
  aeval (Sum.elim (fun k => C (c k)) fun t => if h : t = s then 1 else X (e.symm ⟨t, h⟩)) (R (.inr (e i).1))

def absolute_value_condition_69 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (s : τ),
  Fintype.card (κ ⊕ τ) ≤ n → z s = 1 → (c = 0 ∨ ∃ k, c k = 1) → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    logHeight z ≤ fiber_polynomial_size_bound n * (logHeight c + finrank ℚ F)

def absolute_value_derivative_comparison_1 : Prop := absolute_value_condition_69 → ideal_sheaf_locus_condition

def exists_nonsingular_reduced_system : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  z s = 1 → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) →
    (∀ i, eval (fun i => z (e i).1) (specialized_coordinate_polynomial_1 c s e S.R i) = 0) ∧
      (Matrix.of fun i j => eval (fun i => z (e i).1) (pderiv j (specialized_coordinate_polynomial_1 c s e S.R i))).det ≠ 0

def reduced_equations_degree_bound_1 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s}),
  (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i, (specialized_coordinate_polynomial_1 c s e S.R i).totalDegree ≤ n

def number_field_absolute_value_condition_94 : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : RationalShadowApproximation Sum.isLeft (Sum.elim c z) n) (s : τ) (r : ℕ) (e : Fin r ≃ {t // t ≠ s})
  (v : AbsoluteValue F ℝ), Fintype.card (κ ⊕ τ) ≤ n → (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → ∀ i γ,
    v ((specialized_coordinate_polynomial_1 c s e S.R i).coeff γ) ≤ arithmetic_polynomial_degree_bound_1 n * max 1 (⨆ k, v (c k)) ^ n ∧
      (IsNonarchimedean v → v ((specialized_coordinate_polynomial_1 c s e S.R i).coeff γ) ≤ max 1 (⨆ k, v (c k)) ^ n)

def finite_box_card_lt : Prop := ∀ r n : ℕ, 1 ≤ n →
  Fintype.card (Fin r → Fin (bivariate_degree r n + 1)) < Fintype.card ((Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1))

def integral_polynomial_condition_37 : Prop := ∀ (F : Type) [Field F] (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F) (a : Fin r → F)
  (j : Fin r), 1 ≤ n → (∀ i, (f i).totalDegree ≤ n) → (∀ i, eval a (f i) = 0) →
  (Matrix.of fun i k => eval a (pderiv k (f i))).det ≠ 0 →
    ∃ p : Polynomial F, p ≠ 0 ∧ p.eval (a j) = 0 ∧ ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (exists_complementary_rank_minor : Fin m → Fin r → Fin (bivariate_degree r n + 1))
        (exists_independent_test_columns : Fin m → (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)), m ≤ right_coordinate_count r n ∧
        (p.coeff k = ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det ∨
          p.coeff k = -((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det)

def absolute_value_bound_condition_4 : Prop := finite_box_card_lt → basic_hypothesis_2 → nonzero_coeff_vanishing_criterion → integral_polynomial_condition_37

def coeff_matrix_entry_abs_bound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (A : ℝ), 1 ≤ A → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ A) → ∀ γ col,
    v (mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n) γ col) ≤ ((n + 1) ^ r * A) ^ (r * succ_mul_pow_self r n)

def nonarchimedean_coeff_matrix_entry_bound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ)
  (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r) (A : ℝ), IsNonarchimedean v → 1 ≤ A → (∀ i γ, v ((f i).coeff γ) ≤ A) →
    ∀ γ col, v (mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n) γ col) ≤ A ^ (r * succ_mul_pow_self r n)

def nonarchimedean_det_bound : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (m : ℕ) (M : Matrix (Fin m) (Fin m) F)
  (x : ℝ), IsNonarchimedean v → 1 ≤ x → (∀ i j, v (M i j) ≤ x) → v M.det ≤ x ^ m

def local_absolute_value_condition_10 : Prop := ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (f : Fin r → MvPolynomial (Fin r) F)
  (j : Fin r) (B : ℝ), 1 ≤ n → 1 ≤ B → (∀ i, (f i).totalDegree ≤ n) → (∀ i γ, v ((f i).coeff γ) ≤ arithmetic_polynomial_degree_bound_1 n * B ^ n) →
  ∀ (m : ℕ) (exists_complementary_rank_minor : Fin m → Fin r → Fin (bivariate_degree r n + 1))
    (exists_independent_test_columns : Fin m → (Fin r → Fin (succ_mul_pow_self r n + 1)) × Fin (succ_mul_pow_self r n + 1)), m ≤ right_coordinate_count r n →
    v ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det ≤ absolute_value_count_bound r n * B ^ scaled_arithmetic_coordinate_count r n ∧
      (IsNonarchimedean v → (∀ i γ, v ((f i).coeff γ) ≤ B ^ n) →
        v ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns).det ≤ B ^ scaled_arithmetic_coordinate_count r n)

def local_absolute_value_of_det_bound : Prop := coeff_matrix_entry_abs_bound → nonarchimedean_coeff_matrix_entry_bound → nonarchimedean_det_bound → local_absolute_value_condition_10

def specialized_root_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (a : F), p ≠ 0 → p.eval a = 0 →
  logHeight ![a, 1] ≤ logHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) + finrank ℚ F * Real.log 2

def log_height_of_local_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (u : ι → F)
  (b : κ → F) (A : ℝ) (E : ℕ), 1 ≤ A →
  (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), ∀ k, v (u k) ≤ A * max 1 (⨆ i, v (b i)) ^ E) →
  (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), ∀ k, v (u k) ≤ max 1 (⨆ i, v (b i)) ^ E) →
    logHeight u ≤ finrank ℚ F * Real.log A + E * logHeight (Sum.elim (fun _ : Unit => (1 : F)) b)

def log_height_prepend_one : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (b : κ → F),
  (b = 0 ∨ ∃ k, b k = 1) → logHeight (Sum.elim (fun _ : Unit => (1 : F)) b) = logHeight b

def log_height_le_sum_coordinates : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Type) [Fintype τ] (z : τ → F) (s : τ), z s = 1 →
  logHeight z ≤ ∑ t, logHeight ![z t, 1]

def global_absolute_value_condition_2 : Prop := ∀ r n : ℕ, 1 ≤ n → r + 1 ≤ n →
  Real.log (absolute_value_count_bound r n) ≤ (right_coordinate_count r n * (r * (bivariate_degree r n + 1)) + r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1)) : ℕ)

def number_field_absolute_value_bound_46 : Prop := ∀ n r : ℕ, 1 ≤ n → r + 1 ≤ n →
  r * scaled_arithmetic_coordinate_count r n ≤ fiber_polynomial_size_bound n ∧
    r * (right_coordinate_count r n * (r * (bivariate_degree r n + 1)) + r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1)) + 1) ≤ fiber_polynomial_size_bound n

def absolute_value_size_bound_1 : Prop := exists_nonsingular_reduced_system → reduced_equations_degree_bound_1 → number_field_absolute_value_condition_94 → integral_polynomial_condition_37 → local_absolute_value_condition_10 → specialized_root_height_bound →
  log_height_of_local_bounds → log_height_prepend_one → log_height_le_sum_coordinates → global_absolute_value_condition_2 → number_field_absolute_value_bound_46 → absolute_value_condition_69

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
