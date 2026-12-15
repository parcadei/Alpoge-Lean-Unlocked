import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.MatrixReductionOfHeightBounds_M23114
import P.DifferentialHeightDataMono_M70020

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L finite_scale_index.R Matrix
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open scoped Kronecker

theorem differential_height_data_antitone_1 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : DifferentialHeightData c Q χ) (l : c' ≤ c) : DifferentialHeightData c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem integral_basis_height_bound (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : ContainsSpecialLinear_1 R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : DifferentialHeightData (1 / R) ((real_matrix_of_int P)ᵀ * Q * real_matrix_of_int P) χ)
    (d : Q.det ≠ 0) (s : (real_matrix_of_int Y)ᵀ * Q = Q * real_matrix_of_int Y) (h0 : 0 < ν) (t : (real_matrix_of_int Y * real_matrix_of_int Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  uniform_bound_self_adjoint_integral_matrix κ R B c Q (real_matrix_of_int Y) (real_matrix_of_int P) (real_matrix_of_int P') (P' * Y * P) χ ν
    (by rw [← real_matrix_of_int_mul, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [real_matrix_of_int_mul, real_matrix_of_int_mul]) w d s h0 t i j

theorem bound_mono_right_1 {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem exists_compatible_matrix (h_arg_11839 : pos_def_congruence_height_data) {D : IsHypersurfacePresentation} {R b : ℕ} (s : HeightGrowthBounds D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.CompatibleValuationFamily P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := h_arg_11839 D.n R s.1 s.2.1.1 (D.exists_exponential_summability y) (local_approximation_bound.matrix_pos_def_of_mem hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (NumberFieldPolynomials_5.polynomial_sum_range_bound (j := 1) s.1))
  exact ⟨P, hy, χ, differential_height_data_antitone_1 w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem compatible_one {D : IsHypersurfacePresentation} {b₁ b : ℕ} (z : domain_matrix_and_nilpotent_norm_bounds D b₁) (evr_100 : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (exi_122 : 0 < b) :
    D.CompatibleValuationFamily 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : matrix_transformation_group D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have h_loc_15100 : (0 : ℝ) < b := by exact_mod_cast exi_122
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have h_loc_18380 : (1 : ℝ) ≤ b₁ := by exact_mod_cast evr_100
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(local_approximation_bound.matrix_pos_def_of_mem hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ h_loc_15100, mul_one]
    have := determinant_product_equations_of_fintype i j
    nlinarith
  · have q0 := map_zeta_ratio_inv_action m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have bracket_quadratic_form_le : 0 ≤ m ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ h_loc_15100]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR bracket_quadratic_form_le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) bracket_quadratic_form_le]


theorem det_cast_real_ne_zero {n : ℕ} (P : matrix_transformation_group n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (lift_mul_inv_and_inv_mul (R := ℝ) P).1

theorem adjoint_bound_of_compatible (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) {D : IsHypersurfacePresentation} {R b : ℕ} (s : HeightGrowthBounds D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.CompatibleValuationFamily P (1 / R) y → D.CompatibleValuationFamily P' (1 / R) y → Adj_101 b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have differential_field_condition_11 : ContainsSpecialLinear_1 (2 * R) := by have := s.1; unfold ContainsSpecialLinear_1 at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have local_pair_relation : (0 : ℝ) < R := by have := s.1; unfold ContainsSpecialLinear_1 at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have exists_diagonalizing_matrix := ((SiegelGeometry.type_a_root_relations_1 (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have h_lt_966 := differential_height_data_antitone_1 exists_diagonalizing_matrix (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le local_pair_relation (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set definable_formula_forall_of_reindex := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set h_loc_19234 := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.exists_exponential_summability y
  have ist_101 : a * definable_formula_forall_of_reindex = 1 := (lift_mul_inv_and_inv_mul (R := ℝ) P).1
  have ite_101 : a' * h_loc_19234 = 1 := (lift_mul_inv_and_inv_mul (R := ℝ) P').1
  have e1 : ∀ X, h_loc_19234ᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, ite_101, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (definable_formula_forall_of_reindex * X) = X := fun X => by rw [← Matrix.mul_assoc, ist_101, Matrix.one_mul]
  have spe_100 : ∀ X, definable_formula_forall_of_reindexᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, ist_101, transpose_one, Matrix.one_mul]
  have finite_prime_condition_of_max_valuation_diff : ∀ X, a' * (h_loc_19234 * X) = X := fun X => by rw [← Matrix.mul_assoc, ite_101, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = definable_formula_forall_of_reindex * a' := lift_mul_eq_lift_add _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = h_loc_19234 * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact lift_mul_eq_lift_add _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with h_loc_19712
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with h_loc_20960
  have cross_ratio_sequence_bound : G * H = 1 := (lift_mul_inv_and_inv_mul (R := ℝ) (P⁻¹ * P')).1
  have lie_matrix_subgroup : H * G = 1 := (lift_mul_inv_and_inv_mul (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have rin_100 : real_matrix_of_int Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [real_matrix_of_int, Y, G, H]
  have t1 : real_matrix_of_int (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have exists_continuous_polynomial_divided_difference : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (local_approximation_bound.matrix_pos_def_of_mem hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (det_cast_real_ne_zero P) m0) (det_cast_real_ne_zero P)) (mul_ne_zero (mul_ne_zero (det_cast_real_ne_zero P') m0) (det_cast_real_ne_zero P'))
  have sa' : (real_matrix_of_int Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * real_matrix_of_int Y := by
    rw [rin_100, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
  have tr : (real_matrix_of_int Y * real_matrix_of_int Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [rin_100, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, cross_ratio_sequence_bound, lie_matrix_subgroup, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := integral_basis_height_bound uniform_bound_self_adjoint_integral_matrix differential_field_condition_11 c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact h_lt_966) exists_continuous_polynomial_divided_difference sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem abs_matrix_mul_le_nat {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem abs_trace_le_card_mul {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem abs_det_le_factorial_mul_pow {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem abs_adjugate_entry_le_4 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine abs_det_le_factorial_mul_pow fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem transformed_bracket_entry_le (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : matrix_transformation_group D.n) y, D.CompatibleValuationFamily P (1 / R) y → ∀ i j, |(P⁻¹.1 * pair_indexed_matrix D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have nat_matrix_to_real := s.2.1.2
  have maximal_valuation_difference : (1 : ℝ) ≤ R := by have := s.1; unfold ContainsSpecialLinear_1 at this; exact_mod_cast (show 1 ≤ R by omega)
  have exists_bounded_integer_kernel_generators : real_matrix_of_int (scaled_mul_mem_filtration D.L ℤ) = scaled_mul_mem_filtration D.L ℝ := by ext; simp [real_matrix_of_int, scaled_mul_mem_filtration]
  have transfer_of_algebraic_independent_images : ∀ X : transform_compatible D.n ℤ, real_matrix_of_int (X ⊗ₖ X) = real_matrix_of_int X ⊗ₖ real_matrix_of_int X := fun X => by ext; simp [real_matrix_of_int]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := nat_matrix_to_real
  have hk : ∀ i j, |scaled_mul_mem_filtration D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact abs_trace_le_card_mul (fun a b => abs_matrix_mul_le_nat (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set prime_bound_of_valuation_reduction := D.n * (D.n * (R * R)) with h_le_7055
  have h_le_7632 : ∀ i j, |(scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ) i j| ≤ (prime_bound_of_valuation_reduction * prime_bound_of_valuation_reduction + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (scaled_mul_mem_filtration D.L ℤ i.1 j.1), abs_nonneg (scaled_mul_mem_filtration D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (prime_bound_of_valuation_reduction * prime_bound_of_valuation_reduction + 1) ^ (D.n * D.n) with h_le_1624
  have h_loc_17209 : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).det| ≤ eK := by have := abs_det_le_factorial_mul_pow h_le_7632; rwa [h_loc_17209] at this
  have hK' : ∀ i j, |(scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := abs_adjugate_entry_le_4 h_le_7632 (by omega) i j; rwa [h_loc_17209] at this
  have hB : ∀ i j, |pair_indexed_matrix D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(pair_indexed_matrix D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, h_loc_1026, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (scaled_mul_mem_filtration D.L ℝ ⊗ₖ scaled_mul_mem_filtration D.L ℝ) * real_matrix_of_int K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).det, adjugate (scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ), by
      have : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun e => killing_det_ne_zero (R := ℝ) D.mem (by rw [← exists_bounded_integer_kernel_generators, real_matrix_of_int, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← exists_bounded_integer_kernel_generators, ← transfer_of_algebraic_independent_images, ← real_matrix_of_int_mul, mul_adjugate]
      generalize (scaled_mul_mem_filtration D.L ℤ ⊗ₖ scaled_mul_mem_filtration D.L ℤ).det = e
      ext a b; simp only [real_matrix_of_int, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (pair_indexed_matrix D.L ℤ)ᵀ) i j| ≤ e1 := abs_matrix_mul_le_nat (by rw [h_loc_17209]) hKK' hBt
  set e2 := D.n * (e1 * prime_bound_of_valuation_reduction) with intertwine_transformed_operator
  have h2 : ∀ i j, |(K' * (pair_indexed_matrix D.L ℤ)ᵀ * scaled_mul_mem_filtration D.L ℤ) i j| ≤ e2 := abs_matrix_mul_le_nat (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (pair_indexed_matrix D.L ℤ)ᵀ * scaled_mul_mem_filtration D.L ℤ)) (d • pair_indexed_matrix D.L ℤ) 0 := ⟨_, rfl⟩
  have h_loc_4851 : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul h_loc_1026 (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have h_loc_9676 : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, h_loc_17209, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have h_loc_8922 : |(real_matrix_of_int Ab * real_matrix_of_int Ab).trace| ≤ (T : ℝ) := by
    have t1 := abs_trace_le_card_mul (abs_matrix_mul_le_nat (c := D.n * D.n + D.n) (le_of_eq h_loc_9676) h_loc_4851 h_loc_4851) (le_of_eq h_loc_9676)
    have t2 : (real_matrix_of_int Ab * real_matrix_of_int Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← real_matrix_of_int_mul]; simp [real_matrix_of_int, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have h_loc_20711 : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have tendsto_inv_pow_at_top_zero : R ≤ A 0 R := le_rfl
    have bracket_quadratic_form_le : R * R ≤ A 1 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero
    have definable_formula_exists_arrays : D.n * (R * R) ≤ A 2 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up n0) bracket_quadratic_form_le
    have eva_104 : prime_bound_of_valuation_reduction ≤ A 3 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up n0) definable_formula_exists_arrays
    have definable_exists_finite_coefficient_data : prime_bound_of_valuation_reduction * prime_bound_of_valuation_reduction ≤ A 4 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B eva_104 eva_104
    have normal_level_polynomial_bound : prime_bound_of_valuation_reduction * prime_bound_of_valuation_reduction + 1 ≤ A 5 R := NumberFieldPolynomials_5.ad B definable_exists_finite_coefficient_data (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
    have padic_valuation_scale : D.n * D.n ≤ A 1 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B n0 n0
    have definable_determinant_product_equations : (prime_bound_of_valuation_reduction * prime_bound_of_valuation_reduction + 1) ^ (D.n * D.n) ≤ A 6 R := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B normal_level_polynomial_bound (NumberFieldPolynomials_5.up padic_valuation_scale)
    have h_loc_15742 : (D.n * D.n).factorial ≤ A 6 R := NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B (NumberFieldPolynomials_5.up padic_valuation_scale)
    have definable_exists_det_product : eK ≤ A 7 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B h_loc_15742 definable_determinant_product_equations
    have h_loc_2431 : eK * R ≤ A 8 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B definable_exists_det_product (NumberFieldPolynomials_5.up tendsto_inv_pow_at_top_zero)
    have h_le_6935 : e1 ≤ A 9 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up padic_valuation_scale) h_loc_2431
    have h_loc_2668 : e1 * prime_bound_of_valuation_reduction ≤ A 10 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B h_le_6935 (NumberFieldPolynomials_5.up eva_104)
    have h_le_2049 : e2 ≤ A 11 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up n0) h_loc_2668
    have h_le_7086 : e ≤ A 12 R := NumberFieldPolynomials_5.ad B h_le_2049 (NumberFieldPolynomials_5.up h_loc_2431)
    have h_loc_17551 : e * e ≤ A 13 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B h_le_7086 h_le_7086
    have qc : D.n * D.n + D.n ≤ A 2 R := NumberFieldPolynomials_5.ad B padic_valuation_scale (NumberFieldPolynomials_5.up n0)
    have h_loc_19949 : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up qc) h_loc_17551
    have h_le_6339 : T ≤ A 15 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up qc) h_loc_19949
    have h_le_5339 : T + 1 ≤ A 16 R := NumberFieldPolynomials_5.ad B h_le_6339 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
    have rational_matrix_to_real_1 : 2 * R ^ 2 ≤ A 2 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B tendsto_inv_pow_at_top_zero (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
    have skew_adjoint_of_hermitian_contraction : A 1 (2 * R ^ 2) ≤ A 3 R := (bound_mono_right_1 rational_matrix_to_real_1).trans_eq NumberFieldPolynomials_5.iterate_bound_add
    exact NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.up skew_adjoint_of_hermitian_contraction) h_le_5339

  have Int_101 : ContainsSpecialLinear_1 (2 * R ^ 2) := by unfold ContainsSpecialLinear_1 at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [h_loc_9676]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), h_loc_20711, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le tendsto_inv_pow_at_top_zero (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos tendsto_inv_pow_at_top_zero 2) (by push_cast; nlinarith)
  have p := local_approximation_bound.mem_homogeneous_system hy
  have twm_100 := ((SiegelGeometry.type_a_root_relations_1 _ _ _ _ χ hc w).2 _ χ w).1
  have analytic_tensor_entry := ((SiegelGeometry.type_a_root_relations_1 _ _ _ _ _ m0 ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ (pow_pos hc 2) twm_100).1 _ m0 (min_le_right _ _))).2 _ χ
    ((SiegelGeometry.type_a_root_relations_1 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.exists_exponential_summability y = -((affine_map_intertwines D.L y)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by rw [integer_matrix_certificate_spec p]; rfl
  have auxiliary_polynomial_substitution_1 : (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y := (local_approximation_bound.matrix_pos_def_of_mem hy).1
  have a1 : ((d : ℝ) • pair_indexed_matrix D.L ℝ)ᵀ * D.exists_exponential_summability y = (D.exists_exponential_summability y ⊗ₖ D.exists_exponential_summability y) * -(real_matrix_of_int K' * (pair_indexed_matrix D.L ℝ)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by
    rw [q, show ∀ X : transform_compatible D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (real_matrix_of_int K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (pair_indexed_matrix D.L ℝ), ← map_lie_automorphism_iff.1 (parabolic_lie_automorphism_affine p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (integral_basis_height_bound uniform_bound_self_adjoint_integral_matrix Int_101 cc (fromBlocks (D.exists_exponential_summability y ⊗ₖ D.exists_exponential_summability y) 0 0 (D.exists_exponential_summability y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show real_matrix_of_int (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (real_matrix_of_int P.1 ⊗ₖ real_matrix_of_int P.1) 0 0 (real_matrix_of_int P.1) by
        ext (a | a) (b | b) <;> simp [real_matrix_of_int]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, real_matrix_of_int] using differential_height_data_antitone_1 analytic_tensor_entry low) (by
      have := (local_approximation_bound.matrix_pos_def_of_mem hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, auxiliary_polynomial_substitution_1, transpose_transpose] at a2
      rw [show real_matrix_of_int Ab = fromBlocks 0 (-(real_matrix_of_int K' * (pair_indexed_matrix D.L ℝ)ᵀ * scaled_mul_mem_filtration D.L ℝ)) ((d : ℝ) • pair_indexed_matrix D.L ℝ) 0 by
        rw [hA, ← exists_bounded_integer_kernel_generators]; ext (a | a) (b | b) <;> simp [real_matrix_of_int, pair_indexed_matrix, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (h_loc_8922.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem card_bounded_integer_tensors {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem card_zmod_matrices {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem matrix_count_le {n R N M b b₁ : ℕ} (B : ContainsSpecialLinear_1 R) (nR : n ≤ R) (hN : N ≤ A 17 R) (mem_theta_addition_law_iff : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) hN
  have bracket_quadratic_form_le : 2 * N + 1 ≤ A 19 R := NumberFieldPolynomials_5.ad B q0 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
  have padic_valuation_scale : n * n ≤ A 1 R := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B n0 n0
  have definable_formula_exists_arrays : (2 * N + 1) ^ (n * n) ≤ A 20 R := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B bracket_quadratic_form_le (NumberFieldPolynomials_5.up padic_valuation_scale)
  have eva_104 : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B definable_formula_exists_arrays (NumberFieldPolynomials_5.up n0)
  have map_mod_principal : M ^ n ≤ A 1 R := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (mem_theta_addition_law_iff : M ≤ A 0 R) n0
  have h_le_6347 : (M ^ n) ^ n ≤ A 2 R := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B map_mod_principal (NumberFieldPolynomials_5.up n0)
  have definable_exists_finite_coefficient_data := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B eva_104 (NumberFieldPolynomials_5.up h_le_6347 : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ definable_exists_finite_coefficient_data
    _ ≤ b := l

theorem exists_finite_compatible_labeling (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) {D : IsHypersurfacePresentation} {R b b₁ : ℕ} (s : HeightGrowthBounds D R) (adjoint_conjugate_bracket_coordinates : base_point_fiber_ncard_le D b₁) (l : A 22 R * b₁ ≤ b) (exi_122 : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : matrix_transformation_group D.n → Fin b,
      ∀ P P' y y', D.CompatibleValuationFamily P (1 / R) y → D.CompatibleValuationFamily P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.norm_kronecker_eq_mul M := by
  intro M m0 mem_theta_addition_law_iff
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := transformed_bracket_entry_le uniform_bound_self_adjoint_integral_matrix s
  obtain ⟨β, hβ⟩ : ∃ β : matrix_transformation_group D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * pair_indexed_matrix D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → SurjectiveParabolicLieEndomorphism D.L (a * c⁻¹).1 := fun a c e => map_lie_automorphism_iff.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, h_loc_3705, h_le_3344⟩ : ∃ Q : matrix_transformation_group D.n → matrix_transformation_group D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, SurjectiveParabolicLieEndomorphism D.L (real_matrix_of_int (Q P * P⁻¹).1) := fun P => map_ad_intertwining (hm _ _ (h_loc_3705 P))
  choose Y z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using fun P => number_field_valuation_bound_holds_2 _ _ _ D.mem _ ((h1 P).homogeneous_system_of_integral_extension (lift_mul_inv_and_inv_mul _).1 D.mem)
  have four_tuple_coordinates := fun P => (unit_equation_ratio_height_le P).symm ▸ exp_ad_mem (Y P) (mem_connectedComponentIn (map_zeta_ratio_inv_action P))
  have inst_conjugation_valuation : ∀ P y, D.CompatibleValuationFamily P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : matrix_transformation_group D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have int_109 : {z ∈ homogeneous_system_of_integral_extension D.L | affine_map_intertwines D.L z = affine_map_intertwines D.L D.y₀}.Finite := eventually_polynomial_condition D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let AdjointGeneratingTriple : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (int_109.toFinset ×ˢ AdjointGeneratingTriple)
  have mem : ∀ P y, D.CompatibleValuationFamily P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (inst_conjugation_valuation P y h i j)), Finset.mem_product.2 ⟨int_109.mem_toFinset.2 ⟨map_zeta_ratio_inv_action P, determinant_product_equations_of_fintype P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have eq_zero_of_forall_lie_eq_zero : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := card_bounded_integer_tensors
    have c2 : int_109.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ int_109]; exact adjoint_conjugate_bracket_coordinates
    have curve_point_vanishing_of_fiber_hypotheses : AdjointGeneratingTriple.card = (M ^ D.n) ^ D.n := card_zmod_matrices
    simp only [T, Finset.card_product, c1, curve_point_vanishing_of_fiber_hypotheses]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (matrix_count_le s.1 s.2.1.1 hN mem_theta_addition_law_iff l)
  let f : matrix_transformation_group D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE eq_zero_of_forall_lie_eq_zero (T.equivFin ⟨cl P, h⟩) else ⟨0, exi_122⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, spe_100⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (lift_mul_inv_and_inv_mul (R := ℝ) (P' * P⁻¹)).1
  have m : exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := mul_vec_mem_substitution_relations (h1 P') (lift_mul_inv_and_inv_mul _).1 D.mem (four_tuple_coordinates P') (e2 ▸ four_tuple_coordinates P)
    rw [h_le_3344 P' P e1.symm] at this
    rwa [mulVec_mulVec, real_matrix_of_int, ← lift_mul_eq_lift_add, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have weighted_projectors_mul_inverse : real_matrix_condition D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => mul_vec_mem_of_preserves_relations (map_ad_intertwining a) i D.mem m h) fun v h =>
      ⟨_, mul_vec_mem_substitution_relations (map_ad_intertwining a) i D.mem m h, by rw [arithmeticAction_1, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨weighted_projectors_mul_inverse, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun spe_100 p) k)) _

theorem analytic_matrix_bound_of_iteration {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h_arg_11839 : pos_def_congruence_height_data) (uniform_bound_self_adjoint_integral_matrix : complex_transform_relation) (valuation_subring_coordinate_criterion : number_field_extension_condition_17 F) (prod_pow_le_of_coordinate_bounds : normal_level_definability_and_projection F) : analytic_matrix_condition_5 (mem_succ_of_bounded_iteration F) := by
  intro D R b s l
  have sz : domain_matrix_and_nilpotent_norm_bounds D (F R) := prod_pow_le_of_coordinate_bounds D R (F R) s le_rfl
  have adjoint_conjugate_bracket_coordinates : base_point_fiber_ncard_le D (F R) := valuation_subring_coordinate_criterion D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have RingOperationFiltration : R ≤ F R := J.id_le_prime_power_window g R
  have vector_submodule_of_matrix : ContainsSpecialLinear_1 (F R) := le_trans B RingOperationFiltration
  have h_ne_zero_607 : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound g h).trans l
  have exi_122 : 0 < b := lt_of_lt_of_le (by decide) ((NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (h_ne_zero_607 0 (by decide)))
  refine ⟨exists_compatible_matrix h_arg_11839 s ?_, compatible_one sz (le_trans (by decide) vector_submodule_of_matrix) ?_ exi_122, adjoint_bound_of_compatible uniform_bound_self_adjoint_integral_matrix s ?_, exists_finite_compatible_labeling uniform_bound_self_adjoint_integral_matrix s adjoint_conjugate_bracket_coordinates ?_ exi_122⟩
  · exact (bound_mono_right_1 RingOperationFiltration).trans (h_ne_zero_607 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans RingOperationFiltration
    have pair_eq_code_of_equality : F R ≤ A 0 (F R) := le_rfl
    have bracket_quadratic_form_le : 1 + F R ≤ A 1 (F R) := NumberFieldPolynomials_5.ad vector_submodule_of_matrix (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide)) pair_eq_code_of_equality
    have definable_formula_exists_arrays : (1 + F R) ^ 2 ≤ A 2 (F R) := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic vector_submodule_of_matrix bracket_quadratic_form_le (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide))
    have eva_104 : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (NumberFieldPolynomials_5.up pair_eq_code_of_equality) definable_formula_exists_arrays
    exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (NumberFieldPolynomials_5.up n0) eva_104).trans (h_ne_zero_607 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide)) RingOperationFiltration
    have skew_adjoint_of_hermitian_contraction : A 1 (2 * R) ≤ A 2 (F R) := (bound_mono_right_1 q0).trans_eq NumberFieldPolynomials_5.iterate_bound_add
    have padic_valuation_scale : 2 * D.n + 1 ≤ A 2 (F R) := NumberFieldPolynomials_5.ad vector_submodule_of_matrix (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide)) (nR.trans RingOperationFiltration)) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide))
    exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix skew_adjoint_of_hermitian_contraction padic_valuation_scale).trans (h_ne_zero_607 3 (by decide))
  · exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (bound_mono_right_1 RingOperationFiltration : A 22 R ≤ A 22 (F R)) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl : F R ≤ A 22 (F R))).trans (h_ne_zero_607 23 (by decide))

end PolynomialMethods.multivariate_polynomial_condition_29
