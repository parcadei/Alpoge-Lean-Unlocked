import P.AffineRelationSystem_M05272
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Ab.H
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : IsHypersurfacePresentation) (l : transform_compatible D.n ℚ) (r : Fin D.n → upper_half_plane_relation g ℚ) (τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ)
  (Γ : Subgroup (matrix_transformation_group D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem determinant_product_equations_of_independence (differential_integral_condition_of_trace : matrix_independence_condition_15) (exp_smul_mem_of_tendsto : automorphy_factor_power_identity_1) (integral_bound_of_differential_data : coordinate_lift_iterate_growth_bounds) {D₀ H₀ : IsHypersurfacePresentation} {t₀ φ₀ c₀} (s₀ : valuative_differential_condition D₀) (i₀ : D₀.OrderedFamilyIso D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : RationalLieEmbedding D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n))))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 65) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (q' : ℚ) => PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n))))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 65) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (p : ℕ) => PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n))))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 65) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds q).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c)))))))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 66) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι (fun _ => t₀) (fun _ => t) → LieEndomorphismCompatibility D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      AffineRelationSystem (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' h_arg_12912 Γ', RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) ∧ rational_matrix_bound_2 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ bounded_presentation_embedding H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.OrderedFamilyIso D l ∧ l * l = 1) ∧
        AffineRelationSystem M N b e (p' * a) (q * q') H 1 r' (fun x => τ (aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) h_arg_12912 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∃ γ' ∈ Γ', ∀ y, aeval_eq_zero_iff_of_prime_relation φ (arithmeticAction_1 γ' y) + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation φ y + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) ∧
        ∀ k c₂, GaloisRigidEquations H (fun x => τ (aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) M (N * (p' * a)) (N * b) (h_arg_12912 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          GaloisRigidEquations D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', differential_integral_condition_of_trace⟩ := differential_integral_condition_of_trace D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, exp_smul_mem_of_tendsto⟩ := exp_smul_mem_of_tendsto n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, integral_bound_of_differential_data⟩ := integral_bound_of_differential_data q' n g q
  have : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds q).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c)))))))) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c₁) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 65) := ⟨PolynomialMethods.FiniteVariableFamily.EtaleSolution.le⟩
  have : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds q).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c)))))))) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds c₃) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 65) := ⟨PolynomialMethods.FiniteVariableFamily.EtaleSolution.le⟩
  obtain ⟨e, he⟩ := PolynomialMethods.FiniteVariableFamily.annihilation_scalar_extension (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using trace_power_bound (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex ia la opposite_eigenvalues_mul_eq_one o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, h_loc_19123, kl, rel_index_eq_map_mul_ker, exists_square_decomposition_of_quartic, dl, lv, sp⟩ := differential_integral_condition_of_trace D ι X t X α l s exi_145 eval_eq_zero_of_aeval_eq_zero_of_indep ex ia la
  obtain ⟨Γ', polynomial_model_element, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, wei_130, h_arg_12006, hj⟩ := exp_smul_mem_of_tendsto D H l φ _ exi_145 s rel_index_eq_map_mul_ker exists_square_decomposition_of_quartic u kl
  generalize aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ = z at *
  obtain ⟨ψ, exists_uniform_adjoint_residual_bound⟩ := exists_analytic_local_left_inverse u
  have fx : ∀ y ∈ H.X, aeval_eq_zero_iff_of_prime_relation φ y + z ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := fun y m => u.prime_degree_bounds_map_cast_int_matrix.le ⟨y, m, rfl⟩
  obtain ⟨pair_eq_code_of_equality, cm⟩ : ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) ⊆ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l₀) ∧ ∀ γ, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → pairing_condition_of_abs_det_le γ * l₀ = l₀ * pairing_condition_of_abs_det_le γ := by
    rcases opposite_eigenvalues_mul_eq_one with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => eventual_integrality_after_extension.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have eventually_eq_of_equal_invariants : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (inner_product_bound_pos_1 hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∀ y, aeval_eq_zero_iff_of_prime_relation φ (arithmeticAction_1 γ' y) + z = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← induced_action_eq_arithmetic_action, ← rational_action_mul, ← a, rational_action_mul, induced_action_eq_arithmetic_action, arithmeticAction_1, arithmeticAction_1, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have affine_row_derivative : ∀ y i, valuation_bound_weighted_family H (fun x => τ (aeval_eq_zero_iff_of_prime_relation φ x + z)) M (N * b) ((fun y => 𝒥 (aeval_eq_zero_iff_of_prime_relation φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * valuation_bound_weighted_family D τ M (N * b) (𝒥 ^ N) (aeval_eq_zero_iff_of_prime_relation φ y + z) i := fun y i => by simp only [valuation_bound_weighted_family, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' → pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ → ∀ y ∈ H.X, ∀ k,
      j (arithmeticAction_1 γ' y) ^ (a * N * k) * D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (aeval_eq_zero_iff_of_prime_relation φ y + z) ^ (N * (p * a) * k) =
        H.automorphy_factor_pow_ne_zero_and_continuous (local_parameter H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (aeval_eq_zero_iff_of_prime_relation φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans exi_145), by omega,
    theta_separation_mono h_loc_19123 (by omega), ⟨rel_index_eq_map_mul_ker, exists_square_decomposition_of_quartic⟩, ⟨iterate_growth_bounds_mono (integral_bound_of_differential_data D l₀ r τ (X + (3 * X + 2) ^ c₁) exi_145 s (theta_separation_mono eval_eq_zero_of_aeval_eq_zero_of_indep (by omega)).2.2.2.2.1
      (iterate_growth_bounds_mono o.commuting_span_involution_bound (by omega)) l H φ z pair_eq_code_of_equality rel_index_eq_map_mul_ker exists_square_decomposition_of_quartic (matrix_condition_mono dl (by omega)) u d1 kl) (by omega),
      ⟨differentiable_point_germ_mul_1 ((hl _).2 ⟨𝒥, o.galois_valuation_estimate.1, fun _ _ => rfl⟩) wei_130.1 a, o.galois_valuation_estimate.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨polynomial_model_element.1, polynomial_model_element.2.1, polynomial_model_element.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, def_101, F, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ => ?_⟩
  · rw [← k.2 _ (pair_eq_code_of_equality (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine bounded_complex_family_of_proportional (o.fr γ m' (cm γ a2) _ _ (pair_eq_code_of_equality (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (eventually_eq_of_equal_invariants _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (polynomial_model_element.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, affine_row_derivative, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, affine_row_derivative, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.automorphy_factor_pow_ne_zero_and_continuous _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (eventually_eq_of_equal_invariants y m)
  have dyadic_quadratic_valuation_bound := fun i => (intertwining_condition H).mul_mem (filtered_section_one_iff.1 (f1 i)).1 ((intertwining_condition H).pow_mem h_arg_12006 (a * N * k))
  choose G extend_with_witnesses G2 using fun i => (hl _).1 (dyadic_quadratic_valuation_bound i).1
  have assemble_complex_blocks : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (aeval_eq_zero_iff_of_prime_relation φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, def_101.trans (by exact_mod_cast hom_100 (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨extend_with_witnesses i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := dyadic_quadratic_valuation_bound i
    obtain ⟨C', h'⟩ := vanishing_of_homogeneous_saturation ψ (-aeval_eq_zero_iff_of_prime_relation ψ z) C J
    refine ⟨C', J, u.prime_degree_bounds_map_cast_int_matrix ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (exists_uniform_adjoint_residual_bound y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.prime_degree_bounds_map_cast_int_matrix ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (polynomial_model_element.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← assemble_complex_blocks i _ (matrix_action_mem_of_maps_le (algebraic_adjoin_of_dimension_gap (polynomial_model_element.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← assemble_complex_blocks i y v]
    exact (filtered_section_one_iff.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := vanishing_of_homogeneous_saturation φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (aeval_eq_zero_iff_of_prime_relation φ y + z)) (filtered_section_one_iff.2 ⟨(intertwining_condition H).mul_mem ((intertwining_condition H).pow_mem wei_130 _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.prime_degree_bounds_map_cast_int_matrix ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (eventual_integrality_after_extension.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => assemble_complex_blocks i y m)
  obtain ⟨y, m, rfl⟩ := u.prime_degree_bounds_map_cast_int_matrix.ge ⟨v'.1.1, v⟩
  refine bounded_complex_family_of_proportional (map_ring_bifiltration_exp_mul_exp _ y (rho_single y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast hom_100 (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, affine_row_derivative, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (assemble_complex_blocks i y m)
end finite_scale_index.is_adjoint_weight_basis.Ab.H
