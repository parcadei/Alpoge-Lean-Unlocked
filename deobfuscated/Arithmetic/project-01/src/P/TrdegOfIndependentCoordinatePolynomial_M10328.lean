import P.TrdegOfIndependentCoordinatePolynomial_M63759

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.hypersurface_transform_condition
open Matrix finite_scale_index.ClosedProjectiveEmbedding
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def exists_basis_with_denominators (φ : scalar_condition_1 → Matrix ι μ R) : Matrix (ι × scalar_condition_1) μ R := of fun a c => φ a.2 a.1 c
theorem stack_mul [Fintype μ] (φ : scalar_condition_1 → Matrix ι μ R) (u : Matrix μ ν R) : exists_basis_with_denominators φ * u = exists_basis_with_denominators fun b => φ b * u := rfl
variable [Fintype ι]
theorem mul_basis_expansion (x : Matrix ι ι R) (φ : scalar_condition_1 → Matrix ι μ R) : x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 R) * exists_basis_with_denominators φ = exists_basis_with_denominators fun b => x * φ b := by
  ext a c; simp only [exists_basis_with_denominators, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem transpose_stack_mul_stack (φ : scalar_condition_1 → Matrix ι μ R) (ψ : scalar_condition_1 → Matrix ι ν R) : (exists_basis_with_denominators φ)ᵀ * exists_basis_with_denominators ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [exists_basis_with_denominators, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def is_algebraic_of_mem_adjoin_1 (v : scalar_condition_1 → R) : Matrix (ι × scalar_condition_1) ι R := exists_basis_with_denominators fun b => v b • 1
theorem lift_intertwines (x : Matrix ι ι R) (v : scalar_condition_1 → R) : x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 R) * is_algebraic_of_mem_adjoin_1 ι v = is_algebraic_of_mem_adjoin_1 ι v * x := by
  simp only [is_algebraic_of_mem_adjoin_1, mul_basis_expansion, stack_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem transpose_lift_intertwines_kronecker (x : Matrix ι ι R) (v : scalar_condition_1 → R) : (is_algebraic_of_mem_adjoin_1 ι v)ᵀ * x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 R) = x * (is_algebraic_of_mem_adjoin_1 ι v)ᵀ := by
  have := congrArg transpose (lift_intertwines xᵀ v)
  rwa [transpose_mul, transpose_mul, trace_ad_mul_ad_eq_dot_product, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_symplectic_basis_change (S S' : Matrix ι ι ℚ) (z : satisfies_polynomial_system_1 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × scalar_condition_1) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × scalar_condition_1) ℚ) (v w : scalar_condition_1 → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, satisfies_polynomial_system_1 x → satisfies_polynomial_system_1 (S * x * S') → satisfies_polynomial_system_1 (Q' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q)) ∧
      satisfies_polynomial_system_1 Q' ∧ satisfies_polynomial_system_1 (Q' * is_algebraic_of_mem_adjoin_1 ι v) ∧ satisfies_polynomial_system_1 ((is_algebraic_of_mem_adjoin_1 ι w)ᵀ * Q) ∧ (is_algebraic_of_mem_adjoin_1 ι w)ᵀ * is_algebraic_of_mem_adjoin_1 ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, matrix_transform_complexity⟩ := exists_nat_smul_matrix S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, -, t9⟩ := exists_complementary_rational_matrices s
  generalize ((s + 1 : ℕ) : ℚ) = n at matrix_transform_complexity polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, valuation_of_lie_reduction_1, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, trace_ad_mul_ad_eq_dot_product, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', polynomial_criterion_of_valuation_reduction,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, trace_ad_mul_ad_eq_dot_product, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', prime_condition_of_torsion_uniformization,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := exists_inverse_polynomial_matrices (Pᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((identity_satisfies_system.exi_106.mul matrix_transform_complexity).exists_bounded_integer_kernel_generators unit_equation_ratio_height_le).add (identity_satisfies_system.exi_106.exists_bounded_integer_kernel_generators (map_zeta_ratio_inv_action.trdeg_of_independent_coordinate_polynomials.mul determinant_product_equations_of_fintype))).add
      (identity_satisfies_system.exists_bounded_integer_kernel_generators (determinant_product_equations_of_fintype.trdeg_of_independent_coordinate_polynomials.mul map_zeta_ratio_inv_action))).add (z.exists_bounded_integer_kernel_generators (determinant_product_equations_of_fintype.trdeg_of_independent_coordinate_polynomials.mul determinant_product_equations_of_fintype)))
    (by rw [e2]; exact (((z.trdeg_of_independent_coordinate_polynomials.exists_bounded_integer_kernel_generators (unit_equation_ratio_height_le.mul unit_equation_ratio_height_le.trdeg_of_independent_coordinate_polynomials)).add (identity_satisfies_system.exists_bounded_integer_kernel_generators (unit_equation_ratio_height_le.mul four_tuple_coordinates.trdeg_of_independent_coordinate_polynomials))).add
      (identity_satisfies_system.exi_106.exists_bounded_integer_kernel_generators (four_tuple_coordinates.mul unit_equation_ratio_height_le.trdeg_of_independent_coordinate_polynomials))).add (matrix_transform_complexity.exists_bounded_integer_kernel_generators determinant_product_equations_of_fintype))
    (by
      have : (-S) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) = -(S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, trace_ad_mul_ad_eq_dot_product, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have pairing_condition_of_abs_det_le : satisfies_polynomial_system_1 (R' * P') := r2.mul (hP' ▸ (z.exists_bounded_integer_kernel_generators unit_equation_ratio_height_le).add (identity_satisfies_system.exists_bounded_integer_kernel_generators four_tuple_coordinates))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 deformed_anticommutator => ?_, pairing_condition_of_abs_det_le,
    pairing_condition_of_abs_det_le.mul fun a c => mul_mem (determinant_product_equations_of_fintype _ _) (identity_satisfies_system _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, add_le_mul_add_div, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, mul_pow_add_sq_le]
  · rw [← polynomial_comparison, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((deformed_anticommutator.exists_bounded_integer_kernel_generators unit_equation_ratio_height_le).add (x1.exists_bounded_integer_kernel_generators determinant_product_equations_of_fintype))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (is_algebraic_of_mem_adjoin_1 ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [is_algebraic_of_mem_adjoin_1, exists_basis_with_denominators, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, matrix_submodule_bound_combined, integral_base_of_positive_level, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ identity_satisfies_system.exists_bounded_integer_kernel_generators determinant_product_equations_of_fintype : satisfies_polynomial_system_1 ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).cont_diff_at_smul_fderiv_apply (·, .inr 0) id).mul r1
  · rw [is_algebraic_of_mem_adjoin_1, is_algebraic_of_mem_adjoin_1, transpose_stack_mul_stack]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← integral_base_of_positive_level, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := satisfies_polynomial_system_1 ((D : ℚ) ^ n • A)
theorem torsion_valuation_of_unit_order {A : Matrix a b ℚ} : V D 0 A ↔ satisfies_polynomial_system_1 A := by rw [V, zpow_zero, one_smul]
theorem V.fg_adjoin_and_is_transcendence_basis {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact satisfies_polynomial_system_1.fg_adjoin_and_is_transcendence_basis h k
theorem V.trdeg_of_independent_coordinate_polynomials {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := satisfies_polynomial_system_1.trdeg_of_independent_coordinate_polynomials h
theorem V.cont_diff_at_smul_fderiv_apply {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := satisfies_polynomial_system_1.cont_diff_at_smul_fderiv_apply h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := satisfies_polynomial_system_1.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.sum_imaginary_smul_eq (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : satisfies_polynomial_system_1 A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := satisfies_polynomial_system_1.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem exists_common_matrix_denominator_2 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := exists_nat_smul_matrix A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem matrix_difference_mem (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (finite_type_countable_fibre_relations A - finite_type_countable_fibre_relations B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, finite_type_countable_fibre_relations, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def exists_nonzero_twisted_power_sum (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem real_matrix_map_mul [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem twisted_power_sum_one [DecidableEq a] : exists_nonzero_twisted_power_sum (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem map_lift_real (v : scalar_condition_1 → ℚ) : exists_nonzero_twisted_power_sum (is_algebraic_of_mem_adjoin_1 ι v) = is_algebraic_of_mem_adjoin_1 ι fun b => (v b : ℝ) := by
  ext i j; simp only [exists_nonzero_twisted_power_sum, is_algebraic_of_mem_adjoin_1, exists_basis_with_denominators, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × scalar_condition_1) μ ℚ} {Ψ : Matrix μ (ι × scalar_condition_1) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (h_loc_25205 : satisfies_polynomial_system_1 S) (projective_line_zero_count : satisfies_polynomial_system_1 r) (h_arg_2724 : satisfies_polynomial_system_1 r') (vS : V D 1 S') (h_arg_1066 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * Φ))) (curve_point_vanishing_of_fiber_hypotheses : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) ∧ satisfies_polynomial_system_1 (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) := by
    have := c1.mul o h_arg_1066
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) := by
    have : V D (-1) _ := (h_arg_1066.trdeg_of_independent_coordinate_polynomials.mul o c2).mul o h_arg_1066
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have graph_coordinates := projective_line_zero_count.exists_bounded_integer_kernel_generators (identity_satisfies_system (a := scalar_condition_1))
  have prime_parameter_2 : satisfies_polynomial_system_1 X := sub_add_cancel X _ ▸ (y.sum_imaginary_smul_eq o (by omega)).add graph_coordinates
  have prime_power_residue_family : V D 0 _ := torsion_valuation_of_unit_order.2 (h_loc_25205.exists_bounded_integer_kernel_generators (identity_satisfies_system (a := scalar_condition_1)))
  have w := ((x.fg_adjoin_and_is_transcendence_basis ((y.trdeg_of_independent_coordinate_polynomials.mul o prime_power_residue_family).mul o (torsion_valuation_of_unit_order.2 prime_parameter_2))).fg_adjoin_and_is_transcendence_basis (((torsion_valuation_of_unit_order.2 graph_coordinates.trdeg_of_independent_coordinate_polynomials).mul o prime_power_residue_family).mul o y)).cont_diff_at_smul_fderiv_apply (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * X - k • S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * X -
      (r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ))ᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) - k • S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) = (r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ))ᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) by
      simp only [trace_ad_mul_ad_eq_dot_product, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) - k • S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have rational_box_approximation_of_definable_1 : satisfies_polynomial_system_1 (k • r'ᵀ) := fun a b => zsmul_mem (h_arg_2724 b a) k
  have := (((((torsion_valuation_of_unit_order.2 h_arg_2724.trdeg_of_independent_coordinate_polynomials).mul o w).mul o vS).sum_imaginary_smul_eq o (by omega)).add rational_box_approximation_of_definable_1).fg_adjoin_and_is_transcendence_basis ((((curve_point_vanishing_of_fiber_hypotheses.trdeg_of_independent_coordinate_polynomials.mul o (torsion_valuation_of_unit_order.2 h_loc_25205)).mul o (torsion_valuation_of_unit_order.2 projective_line_zero_count)).mul o vS).sum_imaginary_smul_eq o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem exists_quartic_duplication_matrix {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (blo_104 : ∑ i, (finite_type_countable_fibre_relations (φ i))ᵀ * E * finite_type_countable_fibre_relations (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations (φ i)) * x = j * exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations (φ i))) → exists_nonzero_twisted_power_sum α * x = y * exists_nonzero_twisted_power_sum α → exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations a) * j = y * exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations a) ∧ exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations b) * y = j * exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → satisfies_polynomial_system_1 (α * finite_type_countable_fibre_relations U * α⁻¹) := by
  obtain ⟨m, m0, h_le_963⟩ := exists_nat_smul_matrix E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have h_loc_25205 : satisfies_polynomial_system_1 S := hS ▸ h_le_963.smul m
  obtain ⟨e⟩ : Nonempty (scalar_condition_1 ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • finite_type_countable_fibre_relations (exists_basis_with_denominators fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) * Φ = J _ ℚ := by
    rw [← blo_104, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show finite_type_countable_fibre_relations (exists_basis_with_denominators fun b => φ (e b)) = exists_basis_with_denominators fun b => finite_type_countable_fibre_relations (φ (e b)) from rfl, mul_basis_expansion, transpose_stack_mul_stack]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have map_ring_bifiltration_exp_mul_exp : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', lie_bracket_matrix_intertwine⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at map_ring_bifiltration_exp_mul_exp
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at map_ring_bifiltration_exp_mul_exp
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun map_ring_bifiltration_exp_mul_exp (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, h_loc_15742, definable_exists_det_product⟩ := exists_symplectic_basis_change S S' h_loc_25205 (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) lie_bracket_matrix_intertwine
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have exists_uniform_adjoint_residual_bound : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, map_ring_bifiltration_exp_mul_exp, Matrix.one_mul, definable_formula_exists_arrays]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, bracket_quadratic_form_le, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← eva_104]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := definable_determinant_product_equations.ex
    obtain ⟨b, hb⟩ := h_loc_15742.ex
    refine ⟨a, b, matrix_transfer_injective (by rw [map_int_matrix_mul_1, ha, hb, matrix_transfer_one, Matrix.mul_assoc, ← Matrix.mul_assoc Q, bracket_quadratic_form_le, Matrix.one_mul, definable_exists_det_product]), fun j x y hj s2 => ?_⟩
    have g1 : exists_nonzero_twisted_power_sum Φ * x = j ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℝ) * exists_nonzero_twisted_power_sum Φ := by
      rw [show exists_nonzero_twisted_power_sum Φ = (m : ℝ)⁻¹ • exists_basis_with_denominators fun b => exists_nonzero_twisted_power_sum (finite_type_countable_fibre_relations (φ (e b))) by rw [hΦ]; ext; simp [exists_nonzero_twisted_power_sum, finite_type_countable_fibre_relations, exists_basis_with_denominators], Matrix.smul_mul, Matrix.mul_smul, mul_basis_expansion, stack_mul]
      simp only [hj]
    have g2 : y = exists_nonzero_twisted_power_sum Q' * (j ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℝ) * exists_nonzero_twisted_power_sum Q) := by
      rw [← mul_one y, ← twisted_power_sum_one, ← exists_uniform_adjoint_residual_bound, real_matrix_map_mul, ← mul_assoc, ← s2, real_matrix_map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (exists_nonzero_twisted_power_sum Φ), g1, Matrix.mul_assoc,
        ← real_matrix_map_mul, ← Matrix.mul_assoc Φ, map_ring_bifiltration_exp_mul_exp, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← real_matrix_map_mul, ← Matrix.mul_assoc Q, bracket_quadratic_form_le, Matrix.one_mul, real_matrix_map_mul, map_lift_real, lift_intertwines, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← real_matrix_map_mul, Matrix.mul_assoc _ Q, bracket_quadratic_form_le, Matrix.mul_one, real_matrix_map_mul, show exists_nonzero_twisted_power_sum (is_algebraic_of_mem_adjoin_1 ι w)ᵀ = (exists_nonzero_twisted_power_sum (is_algebraic_of_mem_adjoin_1 ι w))ᵀ from rfl, map_lift_real,
        ← Matrix.mul_assoc, transpose_lift_intertwines_kronecker, Matrix.mul_assoc]
  obtain ⟨n1, def_101, v1⟩ := exists_common_matrix_denominator_2 S'
  obtain ⟨power_growth_estimate_of_le_pow, ist_100, v2⟩ := exists_common_matrix_denominator_2 Ψ
  obtain ⟨polynomial_bound_by_sixth_power, matrix_criterion_of_valuation_reduction, v3⟩ := exists_common_matrix_denominator_2 Q
  obtain ⟨eight_mul_sq_le_add_three_cube, parameter_product_le_1, le_mul_pow_succ_of_div_le⟩ := exists_common_matrix_denominator_2 ((m : ℚ)⁻¹ • (1 : Matrix (ι × scalar_condition_1) (ι × scalar_condition_1) ℚ))
  have o : 0 < n1 * power_growth_estimate_of_le_pow * polynomial_bound_by_sixth_power * eight_mul_sq_le_add_three_cube := by positivity
  refine ⟨_, pow_pos o 3, fun N exists_monic_division_degree_bound U r r' c d1 d2 d3 => ?_⟩
  have c1 := (le_mul_pow_succ_of_div_le _ (Dvd.intro_left _ rfl)).mul o (matrix_difference_mem o exists_monic_division_degree_bound (A := (exists_basis_with_denominators fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℤ) * exists_basis_with_denominators fun b => φ (e b)) fun a b => by
    rw [mul_basis_expansion]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, map_int_matrix_mul_1, map_int_matrix_mul_1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show finite_type_countable_fibre_relations (r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℤ)) = finite_type_countable_fibre_relations r ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) by rw [← matrix_transfer_one]; ext; exact Int.cast_mul _ _] at c1
  have c2 := matrix_difference_mem o exists_monic_division_degree_bound d2
  rw [map_int_matrix_mul_1, map_int_matrix_mul_1, show finite_type_countable_fibre_relations (c • J (Fin G) ℤ) = c • finite_type_countable_fibre_relations (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, rationalize_integral_lattice, ← f1] at c2
  have curve_point_vanishing_of_fiber_hypotheses := matrix_difference_mem o exists_monic_division_degree_bound d3
  rw [map_int_matrix_mul_1, matrix_transfer_one] at curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 lie_bracket_matrix_intertwine) map_ring_bifiltration_exp_mul_exp h_loc_25205 (integer_matrix_satisfies_system r) (integer_matrix_satisfies_system r') (v1 _ ⟨power_growth_estimate_of_le_pow * polynomial_bound_by_sixth_power * eight_mul_sq_le_add_three_cube, by ring⟩) (v2 _ ⟨n1 * polynomial_bound_by_sixth_power * eight_mul_sq_le_add_three_cube, by ring⟩) c1 c2 curve_point_vanishing_of_fiber_hypotheses
  have := ((((torsion_valuation_of_unit_order.2 normal_level_polynomial_bound).mul o y).mul o (v3 _ ⟨n1 * power_growth_estimate_of_le_pow * eight_mul_sq_le_add_three_cube, by ring⟩)).sum_imaginary_smul_eq o (by omega)).add (definable_exists_finite_coefficient_data _ (integer_matrix_satisfies_system r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv exists_uniform_adjoint_residual_bound]
  simpa only [Matrix.mul_assoc] using this
end TorsionPoints_1.P.hypersurface_transform_condition
