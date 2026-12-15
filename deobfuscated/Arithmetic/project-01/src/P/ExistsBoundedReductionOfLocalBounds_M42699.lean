import P.ExistsBoundedRadicalCertificate_M02337

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

def exi_110 {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bounded_reduction_derivative_condition : Prop := ∀ r : ℕ, Function.Bijective (exi_110 (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪exi_110 Y, exi_110 Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖exi_110 (Y * Z)‖ ≤ ‖exi_110 Y‖ * ‖exi_110 Z‖ ∧ ‖exi_110 Yᴴ‖ = ‖exi_110 Y‖ ∧
    ‖exi_110 (Y * Z)‖ ^ 2 = ∑ j, exists_bounded_radical_certificate (Y *ᵥ fun i => Z i j) ∧ (∀ β, exists_bounded_radical_certificate (Y *ᵥ β) ≤ ‖exi_110 Y‖ ^ 2 * exists_bounded_radical_certificate β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖exi_110 Y‖ ≤ r * a

def exists_spanning_family_with_det_norm_sq : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < vector_family_size x ↔ LinearIndependent ℂ x) ∧ 0 ≤ vector_family_size x ∧ vector_family_size x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, vector_family_size (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * vector_family_size x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ vector_family_size x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < vector_family_size x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = vector_family_size x)

def matrix_product_norm_sq_bound_with_commutator : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), derivation_coordinate_condition T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖exi_110 T‖ ≤ 1 →
    ‖exi_110 (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖exi_110 T‖ ^ 4) * ‖exi_110 N‖ ^ 2 - ‖exi_110 (Tᴴ * N - N * Tᴴ)‖ ^ 2

def scaled_nilpotent_norm_sq_le_commutator_sum : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => exi_110 (N a)) →
  exi_110 T ∈ Submodule.span ℂ (Set.range fun a => exi_110 (N a)) → c * ‖exi_110 T‖ ^ 2 ≤ ∑ a, ‖exi_110 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def bounded_reduction_analytic_differentiability : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  derivation_coordinate_condition T U V ε → (∀ a, Commute T (N a) ∧ ‖exi_110 (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖exi_110 T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪exi_110 (N a), exi_110 (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖exi_110 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖exi_110 T‖ ^ 4)) ≤ vector_family_size fun b => exi_110 (x b)

def local_reduction_derivative_condition : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → local_growth_condition Ψ t₀ κ

def vector_family_growth_condition : Prop := ∀ (n d r : ℕ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), CommutingNilpotentFamily d r θ →
  ∀ (p : ℕ) (Φ : ℂ → GeneratedDegreeBound n) (ξ : Fin p → ℂ → GeneratedDegreeBound n) (η : GeneratedDegreeBound n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    CompatibleValuedDerivations d Φ t₀ → IsSmoothForm_1 (Φ t₀) → (∀ a, CompatibleValuedDerivations d (ξ a) t₀) → curve_at_point_condition Φ η t₀ →
    0 < vector_family_size (fun a => exi_110 (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖exi_110 (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪exi_110 (N a), exi_110 (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = vector_family_size (fun a => exi_110 (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖exi_110 ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      local_growth_condition (fun t => vector_family_size fun a => exi_110 (θ (Φ t) (ξ a t))) t₀ κ

def derivative_bound_condition : Prop := ∀ (n d r : ℕ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), CommutingNilpotentFamily d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ coordinate_values : T → GeneratedDegreeBound n) (F η η' : GeneratedDegreeBound n), IsSmoothForm_1 F → tends_to_order d l Φ F →
    tends_to_order d l ξ η → tends_to_order d l coordinate_values η' →
      Tendsto (fun t => ⟪exi_110 (θ (Φ t) (ξ t)), exi_110 (θ (Φ t) (coordinate_values t))⟫_ℂ) l (𝓝 ⟪exi_110 (θ F η), exi_110 (θ F η')⟫_ℂ)

def analytic_derivative_condition_61 : Prop := ∀ (n d r : ℕ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), CommutingNilpotentFamily d r θ →
  ∃ c, IntertwinerKernelBounds d r c fun F => exi_110 ∘ₗ θ F

def local_growth_mul_max_and_disc : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), local_growth_condition Ψ t κ → local_growth_condition W t κ' →
    local_growth_condition (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), local_growth_condition Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    local_growth_condition (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def analytic_differentiability_condition : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → local_growth_condition Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → local_growth_condition Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def bilinear_growth_condition (d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → GeneratedDegreeBound n) (η : GeneratedDegreeBound n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsForm_1 d (Φ s)) →
    t ∈ Metric.ball t₀ R → curve_at_point_condition Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def bilinear_growth_of_intertwiner_bounds : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  IntertwinerKernelBounds d r c θ → bilinear_growth_condition d r c θ

def norm_invariance_under_substitution : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  IntertwinerKernelBounds d r c θ → bilinear_growth_condition d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : GeneratedDegreeBound n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → IsForm_1 d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def orbit_label_condition : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  IntertwinerKernelBounds d r c θ → bilinear_growth_condition d r c θ → ∀ (F ξ coordinate_values : GeneratedDegreeBound n) (g : GL (Fin n) ℂ), IsForm_1 d F → ξ.IsHomogeneous d →
    coordinate_values.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val coordinate_values)⟫_ℂ = ⟪θ F ξ, θ F coordinate_values⟫_ℂ

def system_label_condition : Prop := ∀ (n d : ℕ) (Φ : ℕ → GeneratedDegreeBound n) (g : ℕ → GL (Fin n) ℂ) (F G : GeneratedDegreeBound n), 3 ≤ d → IsSmoothForm_1 F →
  IsSmoothForm_1 G → tends_to_order d atTop Φ F → tends_to_order d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : GeneratedDegreeBound n → GeneratedDegreeBound n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : GeneratedDegreeBound n), 1 ≤ d →
  IntertwinerKernelBounds d r c θ → IsForm_1 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : GeneratedDegreeBound n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def differential_estimate_condition_1 : Prop := ∀ (n d : ℕ) (F : GeneratedDegreeBound n), 3 ≤ d → IsForm_1 d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → GeneratedDegreeBound n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), local_series_growth d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure ObservableFiltrationHypotheses : Prop where
  fixed_subfield : ConvexProjectionFamily
  constraint_indicator_product : submodule_norm_condition_2
  joint_observable_filtration : norm_extension_condition_1
  binary_cubic_value_1 : norm_comparison_condition_2
  dedekind_weierstrass_of_integrality : norm_restriction_condition
  analytic_polynomial_hypothesis_1 : norm_compatibility_condition
  analytic_mv_polynomial_condition_2 : PolynomialEliminationData
  PolynomialMatrices_5 : norm_approximation_condition
  IntegralPolynomial_2 : ConvexProjectionFamily → submodule_norm_condition_2 → norm_extension_condition_1 → norm_comparison_condition_2 → norm_restriction_condition → norm_compatibility_condition → PolynomialEliminationData → norm_approximation_condition → exponent_growth_condition
  extend_with_witnesses : submodule_norm_condition_1
  G2 : normed_submodule_condition
  scaled_corrections_mem_valuation_subring : BoundedPolynomialPresentation
  BinaryPolynomial_1 : BoundedPolynomialPresentation → submodule_norm_condition
  finite_place_chordal_distance_properties : BoundedPolynomialPresentation → submodule_norm_bound
  height_condition_finitely_generated_subfield : BoundedPolynomialPresentation → submodule_norm_bound_1
  exists_preimage_of_mem_degree_zero : SearchEncodingBounds
  A1 : SearchEncodingBounds → multilinear_bounds_and_analyticity
  A2 : intermediate_field_valuation_extension_condition_3
  root_pairing_trichotomy_2 : SearchEncodingBounds → intermediate_field_valuation_extension_condition_3 → form_perturbation_gradient_bound
  derivative_independence : SearchEncodingBounds → intermediate_field_valuation_extension_condition_3 → constant_on_forms_of_locally_constant
  differential_independence_3 : analytic_measure_condition_1
  local_analytic_sublevel_bound_1 : SearchEncodingBounds → analytic_measure_condition_1 → radical_certificate_analytic_extension
  local_section_differentiability_condition : form_perturbation_gradient_bound → analytic_measure_condition
  K1 : EquivariantRadialContraction
  K2 : EquivariantRadialContraction → paired_operator_anticommutator_identity
  prime_level_subgroup_1 : EquivariantRadialContraction → paired_operator_anticommutator_identity → analytic_measure_condition_2
  intermediate_field_analyticity_2 : EquivariantRadialContraction → analytic_measure_condition_3
  decode_assignment : ValuationIntegralityCriterion
  E2 : EquivariantRadialContraction → analytic_integrability_hypothesis
  indexed_polynomial_row : EquivariantRadialContraction → analytic_function_measure_condition
  finitary_prime_condition : EquivariantRadialContraction → ValuationIntegralityCriterion → analytic_integrability_hypothesis → analytic_function_measure_condition → radical_certificate_analytic_growth
  integral_polynomial_hypothesis : EquivariantRadialContraction → paired_operator_anticommutator_identity → analytic_measure_condition_2 → analytic_measure_condition → radical_certificate_analytic_growth → analytic_measure_bound
  E6 : EquivariantRadialContraction → SearchEncodingBounds → Uniform_1
  E7 : EquivariantRadialContraction → analytic_measure_condition_2 → submodule_norm_condition_1 → normed_submodule_condition → analytic_measure_bound_2
  exists_symplectic_action_with_shift : EquivariantRadialContraction → ConvexProjectionFamily → SearchEncodingBounds → measured_family_condition
  N2 : EquivariantRadialContraction → ConvexProjectionFamily → measured_family_condition → Closed_1
  T1 : analytic_measure_condition_3 → intermediate_field_valuation_extension_condition_3 → Closed_1 → reindexed_weighted_element
  adjoint_translation_formula : submodule_norm_condition → submodule_norm_bound → submodule_norm_bound_1 → Fra_100
  AdjointGeneratingTriple : exponent_growth_condition → analytic_measure_condition_2 → analytic_measure_condition_3 → analytic_measure_bound → Uniform_1 → analytic_measure_bound_2 → reindexed_weighted_element → Fra_100 → SearchEncodingBounds →
    form_perturbation_gradient_bound → constant_on_forms_of_locally_constant → exists_matrix_valued_linear_family
  M0 : bounded_reduction_derivative_condition
  FreeGradedGenerators : exists_spanning_family_with_det_norm_sq
  M2 : bounded_reduction_derivative_condition → matrix_product_norm_sq_bound_with_commutator
  lie_word_functional_list : bounded_reduction_derivative_condition → scaled_nilpotent_norm_sq_le_commutator_sum
  analytic_index_list_1 : bounded_reduction_derivative_condition → exists_spanning_family_with_det_norm_sq → matrix_product_norm_sq_bound_with_commutator → bounded_reduction_analytic_differentiability
  valued_number_field_extension_property : local_reduction_derivative_condition
  observable_filtration_of_binary_height_bound : bounded_reduction_derivative_condition → SearchEncodingBounds → multilinear_bounds_and_analyticity → bounded_reduction_analytic_differentiability → local_reduction_derivative_condition → vector_family_growth_condition
  coordinate_algebra_analytic_independence : bounded_reduction_derivative_condition → SearchEncodingBounds → multilinear_bounds_and_analyticity → derivative_bound_condition
  arithmetic_polynomial_condition_5 : bounded_reduction_derivative_condition → SearchEncodingBounds → exists_spanning_family_with_det_norm_sq → scaled_nilpotent_norm_sq_le_commutator_sum → vector_family_growth_condition → derivative_bound_condition → analytic_derivative_condition_61
  S0 : local_growth_mul_max_and_disc
  S1 : local_growth_mul_max_and_disc → analytic_differentiability_condition
  paired_coordinate_locus_1 : local_growth_mul_max_and_disc → Liouville
  TypeARootRelations : SearchEncodingBounds → analytic_differentiability_condition → bilinear_growth_of_intertwiner_bounds
  binary_relation_polynomials : SearchEncodingBounds → form_perturbation_gradient_bound → analytic_measure_condition_1 → radical_certificate_analytic_extension → Liouville → norm_invariance_under_substitution
  obs_100 : analytic_measure_condition_1 → norm_invariance_under_substitution → orbit_label_condition
  DominatesAckermann : SearchEncodingBounds → form_perturbation_gradient_bound → analytic_measure_condition_1 → radical_certificate_analytic_extension → system_label_condition
  LieComparisonWitness : SearchEncodingBounds → form_perturbation_gradient_bound → Lift
  multivariate_relation_bound_1 : SearchEncodingBounds → form_perturbation_gradient_bound → analytic_measure_condition_1 → radical_certificate_analytic_extension → system_label_condition → Lift → rational_matrix_bound → differential_estimate_condition_1
  hyperbolic_of_log_bound_1 : SearchEncodingBounds → analytic_measure_condition_1 → system_label_condition → differential_estimate_condition_1 → Hyperbolic_1

theorem ObservableFiltrationHypotheses.rational_matrix_bound_base (R : ObservableFiltrationHypotheses) : rational_matrix_bound := by
  intro n d hd
  have hO := R.root_pairing_trichotomy_2 R.exists_preimage_of_mem_degree_zero R.A2
  have hB := R.K2 R.K1
  have hK := R.prime_level_subgroup_1 R.K1 hB
  have hS := R.intermediate_field_analyticity_2 R.K1
  have hL := R.A1 R.exists_preimage_of_mem_degree_zero
  obtain ⟨r, θ, hθ⟩ := R.AdjointGeneratingTriple (R.IntegralPolynomial_2 R.fixed_subfield R.constraint_indicator_product R.joint_observable_filtration R.binary_cubic_value_1 R.dedekind_weierstrass_of_integrality R.analytic_polynomial_hypothesis_1 R.analytic_mv_polynomial_condition_2 R.PolynomialMatrices_5) hK hS
    (R.integral_polynomial_hypothesis R.K1 hB hK (R.local_section_differentiability_condition hO) (R.finitary_prime_condition R.K1 R.decode_assignment (R.E2 R.K1) (R.indexed_polynomial_row R.K1))) (R.E6 R.K1 R.exists_preimage_of_mem_degree_zero) (R.E7 R.K1 hK R.extend_with_witnesses R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.fixed_subfield (R.exists_symplectic_action_with_shift R.K1 R.fixed_subfield R.exists_preimage_of_mem_degree_zero))) (R.adjoint_translation_formula (R.BinaryPolynomial_1 R.scaled_corrections_mem_valuation_subring) (R.finite_place_chordal_distance_properties R.scaled_corrections_mem_valuation_subring) (R.height_condition_finitely_generated_subfield R.scaled_corrections_mem_valuation_subring)) R.exists_preimage_of_mem_degree_zero hO
    (R.derivative_independence R.exists_preimage_of_mem_degree_zero R.A2) n d hd
  obtain ⟨c, hc⟩ := R.arithmetic_polynomial_condition_5 R.M0 R.exists_preimage_of_mem_degree_zero R.FreeGradedGenerators (R.lie_word_functional_list R.M0) (R.observable_filtration_of_binary_height_bound R.M0 R.exists_preimage_of_mem_degree_zero hL (R.analytic_index_list_1 R.M0 R.FreeGradedGenerators (R.M2 R.M0)) R.valued_number_field_extension_property)
    (R.coordinate_algebra_analytic_independence R.M0 R.exists_preimage_of_mem_degree_zero hL) n d r θ hθ
  have h4 := R.TypeARootRelations R.exists_preimage_of_mem_degree_zero (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.obs_100 R.differential_independence_3 (R.binary_relation_polynomials R.exists_preimage_of_mem_degree_zero hO R.differential_independence_3 (R.local_analytic_sublevel_bound_1 R.exists_preimage_of_mem_degree_zero R.differential_independence_3) (R.paired_coordinate_locus_1 R.S0)) n d r c _ (by omega) hc h4⟩

theorem ObservableFiltrationHypotheses.hyperbolic_of_observable_filtration (R : ObservableFiltrationHypotheses) : Hyperbolic_1 :=
  have hO := R.root_pairing_trichotomy_2 R.exists_preimage_of_mem_degree_zero R.A2
  have hF := R.local_analytic_sublevel_bound_1 R.exists_preimage_of_mem_degree_zero R.differential_independence_3
  have hP := R.DominatesAckermann R.exists_preimage_of_mem_degree_zero hO R.differential_independence_3 hF
  R.hyperbolic_of_log_bound_1 R.exists_preimage_of_mem_degree_zero R.differential_independence_3 hP (R.multivariate_relation_bound_1 R.exists_preimage_of_mem_degree_zero hO R.differential_independence_3 hF hP (R.LieComparisonWitness R.exists_preimage_of_mem_degree_zero hO) R.rational_matrix_bound_base)

end SmoothHypersurfaces_1.centralizes_rational_vector
