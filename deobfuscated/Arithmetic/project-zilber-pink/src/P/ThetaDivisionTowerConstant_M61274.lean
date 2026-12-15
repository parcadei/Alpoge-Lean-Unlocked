import Mathlib
import P.ArithmeticAction_M22590
import P.PolynomialAtlasHypotheses_M98368
import P.CoefficientBoundOfAlgebraicIndependenc_M37629
import P.NoetherianSetSystem_M14070
import P.LogProductRatioLeMatrixBound_M18978

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

noncomputable section

def complex_parameter_set (m : ℕ) : Set ℂ :=
  {x | IsCM_1 x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def diagonal_off_diagonal_coordinate_condition {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM_1 (x i) else ¬ IsCM_1 (x i) ∧ ∃ N : ℕ, complex_polynomial_relation N (x i) (x k)

def theta_division_tower_constant {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def finite_self_polynomial_relation_locus : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | complex_polynomial_relation N x x}.Finite

def intermediate_field_polynomial_property_2 : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), complex_polynomial_relation N x x → complex_polynomial_relation N (σ x) (σ x)

def cubic_derivative_difference_identity : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, complex_polynomial_relation N x x → x ∈ algebraicClosure ℚ ℂ

def pair_indexed_matrix : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → ∀ m : ℕ, (complex_parameter_set m).Finite

def cm_self_relation_level_bound : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (NoetherianSetSystem t) x → IsAlgebraic (NoetherianSetSystem t) y →
          (minpoly (NoetherianSetSystem t) x).natDegree ≤ m → (minpoly (NoetherianSetSystem t) y).natDegree ≤ m →
            ¬ IsCM_1 x → complex_polynomial_relation N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (NoetherianSetSystem t) x → (minpoly (NoetherianSetSystem t) x).natDegree ≤ m → IsCM_1 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ complex_polynomial_relation N x x

def phase_representation_condition : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (NoetherianSetSystem t) ℂ, FiniteDimensional (NoetherianSetSystem t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ complex_zero_locus_of_ideal p, (fun a => σ (x a)) ∈ complex_zero_locus_of_ideal p

def bounded_hypersurface_condition_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → coordinate_ideal_condition_1 {i, k, i', k'} p →
          {x | x ∈ complex_zero_locus_of_ideal p ∧ diagonal_off_diagonal_coordinate_condition x i k ∧ diagonal_off_diagonal_coordinate_condition x i' k'}.Finite

def elliptic_small_parameter_valuation : Prop := EllipticFunctionArithmetic.SmallParameterValuation

def exists_independent_coeff_decomposition : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def vanishing_on_complex_zero_locus_of_base : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ ideal_zero_locus p, MvPolynomial.eval (theta_division_tower_constant y) G = 0) →
        ∀ x ∈ complex_zero_locus_of_ideal p, MvPolynomial.eval x G = 0

def intermediate_field_and_weierstrass_of_box : Prop :=
  EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition → EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 → EllipticFunctionArithmetic.G.intermediate_field_bound_predicate → exists_dvd_of_box_dimension → finite_self_polynomial_relation_locus ∧ cubic_derivative_difference_identity

def field_polynomial_degree_condition : Prop := finite_self_polynomial_relation_locus → galois_integral_coordinate → pair_indexed_matrix

def field_specialization_criterion : Prop :=
  pair_indexed_matrix → vanishing_of_many_curve_points_2 → exists_small_kernel_vector_3 → period_function_space → EllipticFunctionArithmetic.G.intermediate_field_bound_predicate → EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 → galois_integral_coordinate → cubic_derivative_difference_identity → cm_self_relation_level_bound

def bounded_hypersurface_of_phase_representation : Prop :=
  exists_dvd_of_box_dimension → period_function_space → EllipticFunctionArithmetic.G.intermediate_field_bound_predicate → EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 → differential_field_condition_15 → cm_self_relation_level_bound → phase_representation_condition → bounded_hypersurface_condition_2

def intermediate_polynomial_condition_21 : Prop := bounded_hypersurface_condition_2 → EllipticFunctionArithmetic.J.cm_invariance_under_polynomial_relation → elliptic_small_parameter_valuation

def field_generator_condition_7 : Prop := exists_independent_coeff_decomposition → vanishing_on_complex_zero_locus_of_base

def field_relation_condition_4 : Prop :=
  bounded_hypersurface_condition_2 → vanishing_on_complex_zero_locus_of_base → EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 → EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition → EllipticFunctionArithmetic.J.complex_polynomial_relation_symm → EllipticFunctionArithmetic.small_parameter_specialization_condition

def intermediate_field_polynomial_condition_19 : Prop :=
  finite_self_polynomial_relation_locus ∧ intermediate_field_polynomial_property_2 ∧ cubic_derivative_difference_identity ∧ pair_indexed_matrix ∧ cm_self_relation_level_bound ∧ phase_representation_condition ∧ bounded_hypersurface_condition_2 ∧ exists_independent_coeff_decomposition ∧ vanishing_on_complex_zero_locus_of_base

def field_specialization_condition_1 : Prop :=
  differential_field_condition_15 → galois_integral_coordinate → EllipticFunctionArithmetic.G.intermediate_field_bound_predicate → EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition → EllipticFunctionArithmetic.J.cm_invariance_under_polynomial_relation → EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 →
    exists_dvd_of_box_dimension → intermediate_field_boundedness → field_polynomial_extension_condition → exists_small_kernel_vector_3 → period_function_space → phase_representation_condition → EllipticFunctionArithmetic.SmallParameterValuation

def field_elimination_condition_1 : Prop :=
  differential_field_condition_15 → galois_integral_coordinate → EllipticFunctionArithmetic.G.intermediate_field_bound_predicate → EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition → EllipticFunctionArithmetic.J.complex_polynomial_relation_symm → EllipticFunctionArithmetic.J.polynomial_matrix_condition_4 → EllipticFunctionArithmetic.P.mutual_dependence_and_separation_1 →
    exists_dvd_of_box_dimension → intermediate_field_boundedness → field_polynomial_extension_condition → exists_small_kernel_vector_3 → period_function_space → phase_representation_condition → exists_independent_coeff_decomposition → EllipticFunctionArithmetic.small_parameter_specialization_condition

theorem parameter_condition_eq_small_valuation : elliptic_small_parameter_valuation = EllipticFunctionArithmetic.SmallParameterValuation := rfl

theorem polynomial_condition_of_field_bound (h : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) : intermediate_field_polynomial_property_2 := fun N σ x hx => h σ N x x hx

theorem valuation_sequence_of_coordinate_condition {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : diagonal_off_diagonal_coordinate_condition x i k) : valuation_sequence_condition_2 x i k := by
  unfold diagonal_off_diagonal_coordinate_condition at h
  unfold valuation_sequence_condition_2
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem coordinate_overlap_subset_zero_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (eva_108 : s(i, k) ≠ s(i', k')) :
    {x | x ∈ complex_zero_locus_of_ideal p ∧ diagonal_off_diagonal_coordinate_condition x i k ∧ diagonal_off_diagonal_coordinate_condition x i' k'} ⊆
      {x | x ∈ complex_zero_locus_of_ideal p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ valuation_sequence_condition_2 x i k ∧ valuation_sequence_condition_2 x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', eva_108, valuation_sequence_of_coordinate_condition h1, valuation_sequence_of_coordinate_condition h2⟩

theorem lift_mem_complex_zero_locus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ ideal_zero_locus p) : theta_division_tower_constant y ∈ complex_zero_locus_of_ideal p :=
  map_mem_complex_zero_locus p y hy

theorem polynomial_condition_of_filtration (h2 : intermediate_field_and_weierstrass_of_box) (hB : field_polynomial_degree_condition) (hL : field_specialization_criterion) (hC : bounded_hypersurface_of_phase_representation)
    (int_109 : intermediate_polynomial_condition_21) : field_specialization_condition_1 := by
  intro h_arg_5587 h_loc_20689 continuous_matrix_eq h_arg_9230 h_arg_14826 h_loc_9880 integral_finset h_arg_8557 h_arg_8485 submodule_geometry_eq hne_106 hT
  have c2 := h2 h_arg_9230 h_loc_9880 continuous_matrix_eq integral_finset
  have bounded_rename_monomial_mul_var := hB c2.1 h_loc_20689
  have h_loc_21558 := hL bounded_rename_monomial_mul_var (curve_vanishing_of_field_bound h_arg_9230 h_arg_8557 h_arg_8485) submodule_geometry_eq hne_106 continuous_matrix_eq h_loc_9880 h_loc_20689 c2.2
  exact int_109 (hC integral_finset hne_106 continuous_matrix_eq h_loc_9880 h_arg_5587 h_loc_21558 hT) h_arg_14826

theorem intermediate_field_polynomial_comparison (h2 : intermediate_field_and_weierstrass_of_box) (hB : field_polynomial_degree_condition) (hL : field_specialization_criterion) (hC : bounded_hypersurface_of_phase_representation)
    (h_subset_119 : field_generator_condition_7) (hA : field_relation_condition_4) : field_elimination_condition_1 := by
  intro h_arg_5587 h_loc_20689 continuous_matrix_eq h_arg_9230 h_arg_14427 h_loc_9880 hJ2 integral_finset h_arg_8557 h_arg_8485 submodule_geometry_eq hne_106 hT h_loc_21879
  have c2 := h2 h_arg_9230 h_loc_9880 continuous_matrix_eq integral_finset
  have bounded_rename_monomial_mul_var := hB c2.1 h_loc_20689
  have h_loc_21558 := hL bounded_rename_monomial_mul_var (curve_vanishing_of_field_bound h_arg_9230 h_arg_8557 h_arg_8485) submodule_geometry_eq hne_106 continuous_matrix_eq h_loc_9880 h_loc_20689 c2.2
  exact hA (hC integral_finset hne_106 continuous_matrix_eq h_loc_9880 h_arg_5587 h_loc_21558 hT) (h_subset_119 h_loc_21879) hJ2 h_arg_9230 h_arg_14427

end

end EllipticFunctionArithmetic.C
