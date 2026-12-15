import P.TrdegOfIndependentCoordinatePolynomial_M11720
import P.ExistsPositiveTraceRatio_M89270
import P.MatrixIrreducibilityBound_M89883
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_4607 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_3839 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_11420 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_8831 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G.I
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Filter Topology
open W (BoundedCentralizerWitness isi_100 valuative_differential_condition)
open NormedSpace (exp)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift)
open scoped N.monodromy_comparison_condition
open Complex hiding exp
open P (exists_bounded_polynomial_coefficients)
open H (common_zero_iff_of_span_eq inner_product_bound_pos_2 admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n}
theorem modular_irreducibility_bound (split_frame_polynomial_bound : is_adjoint_weight_basis.differential_integrality_property) (nu : bounded_presentation_pair_estimates) (mem_span_bounded_kernel_vectors : differential_independence_condition_1) (prime_condition_of_exponent_one : differential_basis_criterion) (cont_diff_at_smul_fderiv_apply : analytic_matrix_condition_2) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 11) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 11) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (k : ℕ) => 0 < k ∧ ∀ D : IsHypersurfacePresentation, D.n ≤ n → valuative_differential_condition D →
    ∃ Φ : ℕ → complex_coordinate_condition D.n ℝ → ℝ, ∀ T M y x h, Adj_101 D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.OrthogonalTripotentDecomposition M k E ∧
      1 ≤ 2 * (isi_100 D k E y * √(polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, prime_condition_of_exponent_one⟩ := prime_condition_of_exponent_one n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hν
  obtain ⟨c₂, ope_100⟩ := matrix_irreducibility_bound mem_span_bounded_kernel_vectors n ν c₁
  obtain ⟨a, e, co⟩ := uniform_matrix_exponent nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, bounded_complexity_polynomial_locus⟩ := finite_exponential_sum_estimate
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hc
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hm
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have dot_product_singleton_words : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, exists_subst_hom_preserving_constant⟩ := exists_uniform_quadratic_action_bound D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / sum_100 D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S lie_word_functional_list rational_subspace_weight_condition => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := exists_bounded_witt_lift S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, exists_valuation_comparison_family, split_variable_equiv, t1, t2⟩ := H.exists_polynomial_relation_of_periodic hx S.pt.2.2.1
  obtain ⟨b, evr_100, blm_100⟩ := (prime_condition_of_exponent_one D l T 1 y x h s τ κ one_pos S exists_valuation_comparison_family).2.2.1
  obtain ⟨p1, p2⟩ := exists_bounded_integral_realization one_pos S exists_valuation_comparison_family
  obtain ⟨g, N, exists_symplectic_action_with_shift, g1, g2, eventually_residue_span_bound⟩ := addition_formula_derivatives lie_norm_bound lie_matrix_norm_bound H.weighted_projectors_mul_inverse common_zero_iff_of_span_eq D b x _ evr_100
  have N2 := exists_symplectic_action_with_shift.trans l
  have exists_square_decomposition_of_quartic : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := ope_100 D T N _ x P b.N l N2 exists_square_decomposition_of_quartic K blm_100
  obtain ⟨d0, wK, derivation_coordinate_eq_sum, eventually_residue_span_bound⟩ := eventually_residue_span_bound d W analytic_tensor_entry invariant_period_coefficient h_le_6298
  have exi_119 : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul tez_100 exists_square_decomposition_of_quartic
  have pt : ∀ u ∈ D.X, ∀ (F : transform_compatible D.n ℝ) (Q : matrix_transformation_group D.n) L ℓ γ, real_matrix_condition D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      recursive_degree_bound_1 L ℓ → 0 ≤ ℓ → (W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℝ) * (lie_representation_of_adjoint_generation (Fin N) F * L) =
        (W * lie_representation_of_adjoint_generation (Fin N) γ.1).map (Int.castRingHom ℝ) * lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / sum_100 D u * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) u‖ ^ 2 ∧ recursive_degree_bound_1 ((W * lie_representation_of_adjoint_generation (Fin N) γ.1 * lie_representation_of_adjoint_generation (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / sum_100 D u * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL analytic_at_of_local_condition eL => by
    obtain ⟨σ, p, k, R, h_loc_2974, exists_finite_level_representatives, rk, prime_bound_of_valuation_reduction, hR, e1, e2, spe_100⟩ := eventually_residue_span_bound u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (map_binary_specialization _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 exists_square_decomposition_of_quartic tez_100 d0 K twm_100 _ F p k L R ℓ σ _ _ u mu hF hL analytic_at_of_local_condition (inner_product_bound_pos_2 mu) h_loc_2974 exists_finite_level_representatives rk prime_bound_of_valuation_reduction hR (vec_mul_injective_mul_representation (vec_mul_injective_mul_representation invariant_period_coefficient γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) spe_100
  have map_mul_epsilon_eq : ∀ γ γ' Q : matrix_transformation_group D.n, W * lie_representation_of_adjoint_generation (Fin N) γ.1 * lie_representation_of_adjoint_generation (Fin N) Q.1 = W * lie_representation_of_adjoint_generation (Fin N) γ'.1 * lie_representation_of_adjoint_generation (Fin N) Q.1 →
      D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) = D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ') := fun γ γ' Q e => funext fun u => (derivation_coordinate_eq_sum _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * lie_representation_of_adjoint_generation (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, map_binary_specialization, Matrix.mul_assoc, representation_mul_inv, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have adjoin_image_eq_top_of_base_change := fun u (mu : u ∈ D.X) γ ia => (exists_quadratic_lie_separator (T := 0) (fiber_matrix_pos_def (mem_homogeneous_system_1 mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (quadratic_form_column_eq_one q.1 q.2.1) (representation_power_bound (exists_subst_hom_preserving_constant u mu).1.2.1 N2 (integral_extension_of_valuation_gap (exists_subst_hom_preserving_constant u mu).1 q.2.1)) (by positivity)
      (by rw [← matrix_map_mul_2, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, h_mem_1711, h_loc_19751, h_arg_6844, h_loc_13857⟩ := exists_etale_chart_auxiliary common_zero_iff_of_span_eq cont_diff_at_smul_fderiv_apply M (k := 2 * m) (lie_102 _ exi_119 (fun _ _ => map_mul_epsilon_eq _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have com_109 := (nu D l u mu _ exists_bounded_polynomial_coefficients).2.2.1
      rw [polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation, A.automorphy_factor_base_eq_one common_zero_iff_of_span_eq mu, base_point_inner_product_eq_one common_zero_iff_of_span_eq, norm_one, one_pow, div_one, mul_one] at com_109
      refine (div_le_iff₀ (inner_product_bound_pos_2 mu)).2 ((le_mul_of_one_le_right (by positivity) (com_109.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((quadratic_form_eq_neg_dot_product _ _).ge.trans' ((matrix_reduction_of_auxiliary_bounds exists_bounded_polynomial_coefficients).dot_mul_vec_nonneg_of_mem _))) (exists_subst_hom_preserving_constant u mu).2 _) (inner_product_bound_pos_2 mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (adjoin_image_eq_top_of_base_change u mu γ ia).imp_left T1.trans⟩) (by omega)
  have group_action_of_lie_data : ∀ Q : matrix_transformation_group D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * lie_representation_of_adjoint_generation (Fin N) (γ i).1 * lie_representation_of_adjoint_generation (Fin N) Q.1) p.1 p.2 := fun Q i j q => h_loc_19751 i j (map_mul_epsilon_eq _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, h_arg_6844, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => adjoin_image_eq_top_of_base_change u mu _ (admissible_of_mem_level (h_mem_1711 i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact bounded_complexity_polynomial_locus _ _ _ _ _ _ _ exi_119 (group_action_of_lie_data 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (inner_product_bound_pos_2 mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (trdeg_of_independent_coordinate_polynomials t (q i).1 dot_product_singleton_words)⟩
  clear adjoin_image_eq_top_of_base_change exists_subst_hom_preserving_constant nu co ope_100 prime_condition_of_exponent_one eventually_residue_span_bound twm_100 analytic_tensor_entry invariant_period_coefficient h_le_6298 h_arg_6844
  have specialize_coefficients := S.pt.2.2.2
  rw [← specialize_coefficients] at t1
  have hy := t1.1
  have gy := inner_product_bound_pos_2 hy
  obtain ⟨χ, hχ⟩ := exists_common_tensor_eigenvalue (p := Fin d) (κ := Fin N) p1
  have re : differential_height_family_condition D (exp (ad D.L ℝ h)) := exp_ad_preserves_locus D h
  have shifted_commutator_sandwich_eq_zero : ‖D.automorphy_factor_pow_ne_zero_and_continuous g y‖ ^ 2 = Real.exp χ ^ 2 * sum_100 D y := by
    have shifted_commutator_sandwich_eq_zero := congrArg norm (derivation_coordinate_eq_sum ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← map_binary_specialization, point_representation_one, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * lie_representation_of_adjoint_generation _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => vec_mul_exp_of_eigenvector (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have mul_106 := A.parabolic_automorphism_fixed_vector re hx
    rw [show D.automorphy_factor_pow_ne_zero_and_continuous (g * Matrix.map _ ofRealHom) x = _ from A.automorphy_factor_mul_map_of_real re hx g, ← specialize_coefficients, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at shifted_commutator_sandwich_eq_zero
    rw [← specialize_coefficients] at mul_106
    refine mul_right_cancel₀ (inner_product_bound_pos_2 hx).ne' ?_
    generalize ‖ad_intertwine_mul_vec D _ x‖ = J, ‖D.automorphy_factor_pow_ne_zero_and_continuous g y‖ = j, ‖D.automorphy_factor_pow_ne_zero_and_continuous g x‖ = i at shifted_commutator_sandwich_eq_zero mul_106 g2
    linear_combination (sum_100 D y * (j * J + Real.exp χ * i)) * shifted_commutator_sandwich_eq_zero - j ^ 2 * mul_106 + Real.exp χ ^ 2 * sum_100 D y * g2
  obtain ⟨F, F', δ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_quadratic_lie_separator (fiber_matrix_pos_def (mem_homogeneous_system_1 hx)) (ad_anticommutes_with_scaled_form (mem_homogeneous_system_1 hx) ((mem_fiber_iff (mem_homogeneous_system_1 hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    lie_representation_of_adjoint_generation (Fin N) (F' * exists_congruent_lift_of_small_coordinates ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (admissible_of_mem_level (h_mem_1711 i)) (fun j => by
      rw [← mulVec_mulVec, specialize_coefficients, quadratic_form_map_mul_vec re.1, quadratic_form_column_eq_one f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (representation_power_bound t N2 (integral_extension_of_valuation_gap K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show lie_representation_of_adjoint_generation (Fin N) (exists_congruent_lift_of_small_coordinates ℝ P) = lie_representation_of_adjoint_generation (Fin N) F * lie_representation_of_adjoint_generation (Fin N) (F' * exists_congruent_lift_of_small_coordinates ℝ P) by rw [← matrix_map_mul_2, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [map_ring_bifiltration_exp_mul_exp, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        matrix_map_mul_2 F, show lie_representation_of_adjoint_generation (Fin N) (diagonal _) = _ from tensor_diagonal_eq_diagonal_prod _, Matrix.map_mul, map_binary_specialization]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 map_ring_bifiltration_exp_mul_exp hχ (fun w m μ l z a => mul_tensor_ad_mem (p2 μ l z a) m) wK (real_cast_mem_centralizer split_frame_polynomial_bound sp lie_word_functional_list (h_mem_1711 i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have mul_106 : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(h_loc_13857 y hy).1, shifted_commutator_sandwich_eq_zero, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * lie_representation_of_adjoint_generation (Fin N) (γ i).1 * lie_representation_of_adjoint_generation (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * lie_representation_of_adjoint_generation (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, map_binary_specialization, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((canonical_heights D M).1 _).1 (h_mem_1711 i)).2 a b)).symm, ← map_binary_specialization,
      point_representation_one, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have differential_generating_system_seven := prime_quotient_substitution_relations (bounded_complexity_polynomial_locus _ _ _ _ · · · exi_119 (group_action_of_lie_data P)) t (h_loc_13857 y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (group_action_of_lie_data P) mul_106 dot_product_singleton_words
      (by exact_mod_cast rational_subspace_weight_condition)
  have tendsto_inv_pow_at_top_zero : 0 ≤ polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x := div_nonneg (mul_pos gy (inner_product_bound_pos_2 hx)).le (sq_nonneg _)
  have differential_generating_system : 0 < ‖D.automorphy_factor_pow_ne_zero_and_continuous g y‖ ^ 2 := shifted_commutator_sandwich_eq_zero ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [isi_100, mul_comm 2 m, pow_mul (sum_100 D y), pow_mul (polynomial_differentiation_condition_1.lie_representation_of_adjoint_generation D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg tendsto_inv_pow_at_top_zero _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul differential_generating_system_seven (pow_le_pow_left₀ differential_generating_system.le (difference_eq_sum_self_pairings evr_100 split_variable_equiv t1 t2 g1 g2) m)
    (pow_nonneg differential_generating_system.le _) ((norm_nonneg _).trans differential_generating_system_seven))
  rw [(h_loc_13857 y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos differential_generating_system m).ne']
end finite_scale_index.analytic_on_complex_ball.G.I
