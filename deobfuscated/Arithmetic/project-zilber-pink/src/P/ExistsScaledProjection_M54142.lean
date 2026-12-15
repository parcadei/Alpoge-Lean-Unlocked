import P.ExistsQuarticThetaRelation_M07759
import P.DistLeOfRareResidueError_M96084
import P.GermDerivationRealSpanCondition_M89277
import P.DerivativeBoundsIffList_M31985
import P.SymmetricShearConjugation_M82994
import P.ParabolicConjugationIntegrality_M79344
import P.DifferentialSystemSplitting_M51670
import P.MemOfCoordinateExtension_M25734
set_option autoImplicit false
noncomputable section

section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem small_range_index_lower_bound (l1 : coefficientNorm_1) (exists_bounded_integral_solution : invariant_submodule_condition) (g : ℕ) (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : upper_half_plane_relation g ℚ), SiegelGeometry.SmallRangeSequence 𝔥 τ →
    finite_index_span_condition 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : upper_half_plane_relation g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      has_normalized_inverse_data ((N + 2) ^ c : ℕ) e ∧ exists_derivation_over_algebraic_extension e = (q : ℚ) • ε := by
  obtain ⟨c₁, h_arg_10176, exists_bounded_integral_solution⟩ := exists_bounded_integral_solution (power_series_order_ideal g × power_series_order_ideal g) _ (hB₀.E 1) (differentiable_function_integral_estimate.R.card_index_product_le hB₀ hg₀)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_10176
  have h_loc_14365 := differentiable_function_integral_estimate.R.card_order_ideal_le_1 hB₀ hg₀
  set n := Fintype.card (power_series_order_ideal g)
  obtain ⟨c₂, h_arg_13518, h2⟩ := differentiable_function_integral_estimate.R.exists_power_bound_of_coeff (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 6) hB₀ ?_) (by norm_num); rw [h_arg_13518]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff => ?_⟩
  let ι := {A : upper_half_plane_relation g ℤ // has_normalized_inverse_data N A ∧ exists_derivation_over_algebraic_extension A ∈ 𝔥} × (power_series_order_ideal g × power_series_order_ideal g)
  have cm : ∀ X : upper_half_plane_relation g ℚ, (∀ i : ι, (exists_derivation_over_algebraic_extension i.1.1 * X - X * exists_derivation_over_algebraic_extension i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, derivative_bounds_iff_list.2 b, a⟩, (i, j))) (sp hA))
  have relation_idempotent_presentation : ∀ X : upper_half_plane_relation g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → arithmetic_analytic_parametrization_base_change ℝ X * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * arithmetic_analytic_parametrization_base_change ℝ X := fun X h =>
    sub_eq_zero.1 (bracket_span_le (U := ⊥) (fun A hA => by
      change arithmetic_analytic_parametrization_base_change ℝ X * arithmetic_analytic_parametrization_base_change ℝ A - arithmetic_analytic_parametrization_base_change ℝ A * arithmetic_analytic_parametrization_base_change ℝ X = 0
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, h A hA, sub_self]) _ ad.2.2)
  have evr_100 : ∀ (i : ι) k, |is_term_add i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    derivative_bounds_iff_list.1 (by push_cast; exact normalized_inverse_double i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have projection_eq_of_bracket_eq_zero : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have transpose_mul_form_eq_form_mul : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have closed_pair_orbit_bound : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : upper_half_plane_relation g ℤ // has_normalized_inverse_data P φ ∧ ∀ A ∈ 𝔥, A * exists_derivation_over_algebraic_extension φ = exists_derivation_over_algebraic_extension φ * A}
  have decode_assignment : arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ ε = arithmetic_analytic_parametrization_base_change ℝ ε := by rw [← matrix_condition_base_change_mul, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * arithmetic_analytic_parametrization_base_change ℝ ε).trace := fun φ =>
    IntegralMatrixLattices.exists_integer_trace_1 φ.1 (arithmetic_analytic_parametrization_base_change ℝ ε) (exists_derivation_over_algebraic_extension φ.1 * ε).trace (by
      rw [← to_real_of_int]; change _ * (arithmetic_analytic_parametrization_base_change ℝ _ * _) = arithmetic_analytic_parametrization_base_change ℝ _ * _
      rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, ← mul_assoc, ← finite_prime_condition_of_max_valuation_diff _ φ.2.2, mul_assoc, e1]) (by rw [← trace_matrix_base_change, matrix_condition_base_change_mul, ← to_real_of_int]; rfl)
  choose y hy using ex
  obtain ⟨q, z, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (exists_bounded_integral_solution (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => is_term_add i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (evr_100 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (derivative_bounds_iff_list.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := period_commuting_matrix_relation l1 ad.1 decode_assignment (by rw [← base_change_symplectic_form, ← matrix_condition_base_change_mul, ← e2, matrix_condition_base_change_mul]; rfl) (relation_idempotent_presentation ε spe_100)
          (to_real_of_int φ.1 ▸ relation_idempotent_presentation _ φ.2.2) (normalized_inverse_cast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨valuation_nat_eq_one_of_comap_eq (arithmetic_analytic_parametrization_base_change ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← to_real_of_int]; change (arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension i.1.1) * arithmetic_analytic_parametrization_base_change ℝ ε - arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension i.1.1)) _ _ = _
        rw [← matrix_condition_base_change_mul, ← matrix_condition_base_change_mul, spe_100 _ i.1.2.2]; simp
      · exact (weighted_sum_eq_matrix_trace φ.1 _).trans (hy φ).symm⟩
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ z : power_series_order_ideal g × power_series_order_ideal g → ℤ, (∀ i : ι, ∑ k, is_term_add i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) = exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left transpose_mul_form_eq_form_mul _
  refine ⟨q, weighted_degree_sequence_condition.G.bounded_doubled_coordinates z, bracket_quadratic_form_le, definable_formula_exists_arrays.trans le, derivative_bounds_iff_list.2 fun i j => (eva_104 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε) = (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, spe_100 A hA, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z (fun i => by simpa using definable_exists_finite_coefficient_data (.inl i)) A hA]
  have d2 : ∀ φ : ι', (exists_derivation_over_algebraic_extension φ.1 * (exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have shifted_commutator_sandwich_eq_zero : (exists_derivation_over_algebraic_extension φ.1 * exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z)).trace = q * y φ :=
      (weighted_sum_eq_matrix_trace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast definable_exists_finite_coefficient_data (.inr φ))
    have mul_106 : (exists_derivation_over_algebraic_extension φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_matrix_base_change, matrix_condition_base_change_mul, Rat.cast_intCast, hy, ← to_real_of_int]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, shifted_commutator_sandwich_eq_zero, mul_106, smul_eq_mul, sub_self]
  generalize exists_derivation_over_algebraic_extension (weighted_degree_sequence_condition.G.bounded_doubled_coordinates z) - (q : ℚ) • ε = δ at *
  let f : (power_series_order_ideal g × power_series_order_ideal g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨weighted_degree_sequence_condition.G.bounded_doubled_coordinates, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, tez_100, twm_100, rfl⟩
        exact d2 ⟨weighted_degree_sequence_condition.G.bounded_doubled_coordinates w, derivative_bounds_iff_list.2 fun i j => (tez_100 (i, j)).trans (by exact_mod_cast p2), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w twm_100⟩)
    ((exists_bounded_integral_solution ι (2 * N) (fun i => is_term_add i.1.1 i.2) 0 fun i => ⟨by simp, evr_100 i⟩).1 (valuation_nat_eq_one_of_comap_eq (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have blo_104 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold PlaceSpecialization at s
      change (exists_derivation_over_algebraic_extension i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * exists_derivation_over_algebraic_extension i.1.1) _ _ = 0
      generalize exists_derivation_over_algebraic_extension i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + blo_104 * A * j * δᵀ * j
          + j * Aᵀ * blo_104 * δᵀ * j]
      rfl)
  refine matrix_base_change_injective (K := ℝ) (((symplectic_trace_nonpos_and_eq_zero l1 ad.1 (relation_idempotent_presentation δ d1)).2 ?_).trans matrix_base_change_zero.symm)
  have := trace_matrix_base_change (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrix_condition_base_change_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, base_change_symplectic_form, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem DifferentialGeneratingSystem.exists_scaled_projection (F : DifferentialGeneratingSystem) (differential_submodule_condition_1 : quartic_theta_matrix_submodule_condition) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ PolynomialMatrix_4.E 1 R₀) : ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 11 R₀ ∧ ∀ (a : Bool → WittCoordinateLift (g + r)) (N : ℕ), (∀ j, period_matrix_bound_3 c (a j)) →
    PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) N → ∃ 𝔮, PolynomialExpressionBound 𝔮 ((N + 2) ^ e) ∧ is_admissible_matrix.subobject_of_weighted_submodule (a true) ≤ 𝔮 ∧ 𝔮 ≤ arithmetic_lie_lift ⊥ (a true) ∧
      ∀ T : Bool → WittCoordinateLift (g + r), (∀ j, T j ∈ theta_coordinate_value_pow_four_transform g r) → is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T) → transfer_invariant_valuation_predicate (T true) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (is_admissible_matrix.subobject_of_weighted_submodule (a true)) := by
  obtain ⟨e, h_arg_13727, differential_submodule_condition_1⟩ := differential_submodule_condition_1 (g + g) (r + r) c hc _ (hB₀.E 1) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hB₀ hg₀ hg₀) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hB₀ hr₀ hr₀) hc₀
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_13727
  refine ⟨e, h_arg_13727, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.invariant_block_sum fun j => (ha j).1
  have ad := F.arithmetic_lie_lift_small_range m orthogonal_splitting_bot
  obtain ⟨h, _, h1, h2, -⟩ := differential_submodule_condition_1 _ _ N (((F.card_budget_le g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have evr_100 : transfer_invariant_valuation_predicate (polynomial_sum_range_bound a) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (block_diagonal_linear_map_1 (is_admissible_matrix.subobject_of_weighted_submodule (a true))) := mem_complexification_iff.2 fun l => by
    rw [gb, map_mem_differential_space _ (map_zero l)]
    exact ⟨block_diagonal_entry _ _ _, block_diagonal_entry _ _ _, by rw [block_diagonal_entry, if_pos rfl]; exact mem_complexification_iff.1 (F.small_range_sequence_of_det (ha true).1).2.2 l⟩
  have blm_100 : witt_lie_lift ⊥ (polynomial_sum_range_bound a) ≤ block_diagonal_linear_map_1 (is_admissible_matrix.subobject_of_weighted_submodule (a true)) := sup_le (F.transform_subobject_le_lie m evr_100) (doubled_bot_le _)
  let 𝔮 : Lie (g + r) := lie_of_predicate (fun A => ∃ Y ∈ arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a) ⊓ block_diagonal_linear_map_1 ⊤, exists_subst_hom_preserving_constant true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, ad_mem_of_mem_derivation_residue h k, by rw [substitution_sub, subst_mul_3, subst_mul_3, h.2.1, k.2.1]; simp⟩)
  have bracket_quadratic_form_le : ∀ Y ∈ arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a), exists_subst_hom_preserving_constant true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := commutator_stability_of_lift.1 hY
    obtain ⟨d, y2⟩ := theta_elimination_iff.1 y2
    refine ⟨lie_comparison_of_root_relations fun j => exists_subst_hom_preserving_constant j j Y, ⟨commutator_stability_of_lift.2 ⟨fun b hb => ?_, theta_elimination_iff.2 ⟨d, analytic_parametrization_of_family y2.exists_subst_hom_preserving_constant⟩⟩, block_diagonal_entry _ _ _, block_diagonal_entry _ _ _,
      trivial⟩, block_diagonal_entry _ _ _⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := blm_100 hb
    obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := blm_100 (mixed_anticommutator_eq_scaled_delta b hb)
    refine (congrArg (· ∈ witt_lie_lift ⊥ (polynomial_sum_range_bound a)) (ext_substitution fun s t => ?_)).mpr (mixed_anticommutator_eq_scaled_delta b hb)
    rw [substitution_sub, subst_block_mul, block_mul_diagonal]
    cases s <;> cases t
    · rw [substitution_sub, subst_mul_3, subst_mul_3, shifted_commutator_sandwich_eq_zero, mul_106]; simp
    · rw [shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]; simp
    · rw [mul_106, scaled_product_le_scaled_sq]; simp
    · rw [substitution_sub, subst_mul_3, subst_mul_3, shifted_commutator_sandwich_eq_zero, mul_106]; simp
  refine ⟨𝔮, ⟨1, laurent_series_compatible_one, ?_⟩, F.transform_subobject_le_lie (ha true).1 (mem_complexification_iff.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have mixed_anticommutator_eq_scaled_delta : Y ∈ Submodule.span ℚ (Set.range fun k => exists_derivation_over_algebraic_extension (h k)) := mem_of_matrix_base_change_mem (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact map_mem_matrix_span (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (base_change_mem_complex_lie hY.1)))
    refine (Submodule.mem_comap (f := block_projection true true)).1 (Submodule.span_le.2 ?_ mixed_anticommutator_eq_scaled_delta)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨bracket_quadratic_form_le _ (mem_of_matrix_base_change_mem (K := ℂ) (U := (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), exists_subst_hom_preserving_constant true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (one_action_apply_2 _).symm⟩
  · have := bracket_quadratic_form_le _ (mem_complexification_iff.1 ad.2.2 l)
    rwa [gb, map_mem_differential_space _ (map_zero l), block_diagonal_entry, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := block_mem_complexified_subspace (linear_map_mem_of_span blm_100 (F.mul_mem_witt_span m orthogonal_splitting_bot (base_change_mem_complex_lie hY.1)))
    rw [gb, substitution_sub, subst_block_mul, block_mul_diagonal] at this
    exact F.mem_arithmetic_lie_lift (ha true).1 orthogonal_splitting_bot (theta_elimination_iff.2 ((theta_elimination_iff.1 (commutator_stability_of_lift.1 hY.1).2).imp fun _ h => h.exists_subst_hom_preserving_constant true))
      (linear_map_mem_of_span (le_sup_left.trans (F.witt_splitting_of_transform (ha true).1 orthogonal_splitting_bot)) this)
  · have := block_mem_complexified_subspace (F.prime_quotient_substitution_relations m k evr_100)
    rwa [(F.invariant_block_sum hT).2, block_diagonal_entry, if_pos rfl] at this
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem DifferentialGeneratingSystem.exists_bounded_lie_exponent (F : DifferentialGeneratingSystem) (analytic_compatibility : analytic_continuation_condition_5) (ms : lie_submodule_uniform_exponent_bound) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ PolynomialMatrix_4.E 1 R₀) : ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    period_matrix_bound_3 c a → is_admissible_matrix.SmallRangeSequence 𝔮 a → PolynomialExpressionBound 𝔮 N → ∃ (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ has_normalized_inverse_data ((N + 2) ^ e : ℕ) v₀ ∧ finite_index_span_condition 𝔥.toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, algebraic_descent_of_valuation_tests A' = A) ∧ (∀ b ∈ B, ∃ S, bounded_aeval_of_common_denominator 0 0 b S ∈ 𝔮) ∧
      ∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T - arithmetic_analytic_parametrization_base_change ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_matrix_subspace ℝ B := by
  obtain ⟨e, h_arg_13727, ms⟩ := ms g r c hc _ (hB₀.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hr₀) hc₀
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_13727
  refine ⟨e, h_arg_13727, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, bracket_quadratic_form_le, definable_formula_exists_arrays, s1, v1, -, exists_alg_equiv_of_fixed_values, tez_100, twm_100, h_lt_1216, p1', -⟩ := ms 𝔮 a N red (F.exists_spanning_field_generators ad) sz
  obtain ⟨p, d, exists_preimage_of_mem_degree_zero, adjoint_relation_of_local_coordinates⟩ := F.symmetric_shear_conjugation ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : is_admissible_matrix.SmallRangeSequence 𝔮 T) => (((F.linear_independence_eq g r _ (F.linear_independence_eq g r _ p).1).2.2.2 _ _ (local_matrix_data_inv d exists_alg_equiv_of_fixed_values)).2.2 T h.1).2.1 h
  obtain ⟨exi_200, le, eq, -⟩ := (analytic_compatibility g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 tez_100
  have mem : ∀ A ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔩, ∀ v ∈ analytic_composition_bound 𝔩, _ ∈ 𝔮 := fun A hA v wed_100 => exists_preimage_of_mem_degree_zero A v 0 (exi_200.1 A hA) ▸
    (exists_alg_equiv_of_fixed_values _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ exi_200).1 _).2 ⟨0, fun _ => rfl, A, hA, v, wed_100, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, bracket_quadratic_form_le, definable_formula_exists_arrays, derivative_bounds_iff_list.2 (by exact_mod_cast v1), h_lt_1216, p1', exi_200.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.recover_common_denominator_parameter _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := adjoint_relation_of_local_coordinates T h.1
    have := ((analytic_compatibility g r _ t1).2.1 _ _ _ exi_200).1.1 ((congrArg (is_admissible_matrix.SmallRangeSequence · _) (eq (twm_100 ad))).mp (tr T h))
    rw [matrix_submodule_bound_combined, integral_base_of_positive_level] at this
    exact ⟨this.1, this.2.1⟩
theorem differential_system_uniform_bound (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (analytic_compatibility : analytic_continuation_condition_5) (ms : lie_submodule_uniform_exponent_bound) (differential_submodule_condition_1 : quartic_theta_matrix_submodule_condition) (exists_bounded_integral_solution : invariant_submodule_condition) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ PolynomialMatrix_4.E 1 R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (R : G) (N : ℕ), PairedSiegelActions ρ π 𝒯 →
    (integral_matrix_over_ring ℚ (ρ true R) - 1) * (integral_matrix_over_ring ℚ (ρ true R) - 1) = 0 → PlaceSpecialization (integral_matrix_over_ring ℚ (ρ true R) - 1) → algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, period_matrix_bound_3 c₀ (a j)) → PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) N → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T)) → ∀ s ∈ 𝒯,
    (∀ γ, integral_matrix_over_ring ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ arithmetic_lie_lift (valuation_subspace_2 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight_1 N' (s true) := by
  obtain ⟨c₁, h_arg_10176, proj_comp_smul_add⟩ := F.exists_scaled_projection differential_submodule_condition_1 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, h_arg_2458, parabolic_conjugation_integrality⟩ := F.exists_bounded_lie_exponent analytic_compatibility ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, h_arg_3694, h_arg_10769⟩ := small_range_index_lower_bound F.l1 exists_bounded_integral_solution g R₀ hB₀ hg₀
  have h_loc_14365 := differentiable_function_integral_estimate.R.card_order_ideal_le_1 hB₀ hg₀
  obtain ⟨c₄, h_arg_2327, valuation_eq_uniformizer_pow_2⟩ := differentiable_function_integral_estimate.R.exists_power_bound_of_coeff (Fintype.card (power_series_order_ideal g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 11) hB₀ ?_) (by norm_num); rw [h_arg_2327]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 add_le_mul_add_div a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := proj_comp_smul_add a N red sz
  have matrix_relation_of_mem : ∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (commutator_stability_of_lift.1 (unit_equation_ratio_height_le hA)).2, linear_map_mem_of_span determinant_product_equations_of_fintype (four_tuple_coordinates T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, bracket_quadratic_form_le, bv, s1, s2, hb, h1, h2, h3⟩ := parabolic_conjugation_integrality 𝔮 _ _ (red true) (matrix_relation_of_mem a ha) map_zeta_ratio_inv_action
  have ana_103 : ∀ γ δ, period_relation_action ℚ (ρ true γ) (integral_matrix_over_ring ℚ (ρ true δ) - 1) = integral_matrix_over_ring ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [conjugation_action_sub_one, map_mul, map_mul, map_inv]
  have exists_factorial_unit_bound : ∀ δ, algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℚ (ρ true δ) - 1) = integral_matrix_over_ring ℚ (π true δ) - 1 := fun δ => by
    rw [valuation_descent_sub, descent_one_1, integral_matrix_over_ring, integral_matrix_over_ring, (D.admissible_on_group true δ).2]; rfl
  have exists_integral_regular_representation : ∀ γ, ArithmeticAnalyticParametrization 0 (integral_matrix_over_ring ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => ana_103 γ R ▸ ArithmeticAnalyticParametrization.period_map_absolute_value_bound
    ⟨r2, by rw [sub_mul, mul_adjoined_constants_eq (D.admissible_on_group true R).1]; simp⟩ (D.admissible_on_group true γ).1
  have deformed_anticommutator : ∀ γ, (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) * (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← exists_factorial_unit_bound, ← descent_mul_1 (exists_integral_regular_representation γ) (exists_integral_regular_representation γ), ← ana_103, ← period_relation_action_mul_1, r1, period_action_zero_1]; rfl
  have h_loc_1655 : ∀ γ, (integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹)) - 1) * (integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← map_germ_expression_sub_one, ← matrix_condition_base_change_mul, deformed_anticommutator, matrix_base_change_zero]
  have xs : ∀ γ, PlaceSpecialization (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.exists_symmetric_matrix_decomposition (exists_integral_regular_representation γ)
    rwa [exists_factorial_unit_bound] at h
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := specialization_of_invariant_family D.pure R deformed_anticommutator xs
  have wei_130 : ∀ T ∈ 𝒯, complex_of_rooted_direction_system (local_component_lifting (T true)) ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting (a true))) := fun T h =>
    mem_residue_of_complex_lift (linear_map_mem_of_span (le_sup_left.trans (F.local_lift_mem_weighted_submodule exists_affine_fourth_power_repr (m a ha _) orthogonal_splitting_bot)) (four_tuple_coordinates T (m T h) (ad T h))) (F.projection_matrix_compatibility (m T h _))
  have ja : ∀ δ, period_relation_action ℝ (π true δ) (complex_of_rooted_direction_system (local_component_lifting (a true))) ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting (a true))) := fun δ => by
    have := wei_130 _ (D.trace_span_of_paired_scalars δ a ha)
    rwa [F.local_lift_equivariant (m a ha _) (D.admissible_on_group true δ).1 (D.admissible_on_group true δ).2, (symplectic_action_mem_and_intertwine F.exists_square_decomposition_of_quartic _ (τ := local_component_lifting _) (m a ha _).2).2] at this
  have nonarchimedean_sum_le_one_mul : SiegelGeometry.lie_subspace_compatible 𝒰 (local_component_lifting (a true)) := mem_subfield_of_algebraic_sequence _ ⟨a, ha, rfl⟩
  have exists_bezout_on_zero_locus : SiegelGeometry.lie_subspace_compatible 𝒰 (local_component_lifting (s true)) := mem_subfield_of_algebraic_sequence _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, shifted_commutator_sandwich_eq_zero, mul_106, spe_100, finite_prime_condition_of_max_valuation_diff, hk, sk, jacobian_matrix_identity, tez_100⟩ := lie_span_square_zero F.l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 u1 (by rintro _ ⟨γ, rfl⟩; exact deformed_anticommutator γ) nonarchimedean_sum_le_one_mul exists_bezout_on_zero_locus
    (by rintro _ ⟨γ, rfl⟩
        refine isi_100 exists_affine_fourth_power_repr nonarchimedean_sum_le_one_mul.1 (directional_product_mem ?_)
        rw [map_germ_expression_sub_one, (mat_110 (h_loc_1655 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.mem_normalizer_of_lie_lift exists_affine_fourth_power_repr (m s hs _) valuation_subspace_splitting (nu γ); rwa [exists_factorial_unit_bound] at this) (wei_130 s hs) (h3 _ (matrix_relation_of_mem a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.mem_normalizer_of_lie_lift exists_affine_fourth_power_repr (m a ha _) orthogonal_splitting_bot (unit_equation_ratio_height_le x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_arg_10769 𝔥 _ _ ε (h3 _ (matrix_relation_of_mem a ha)).1 (index_bound_mono s1 (add_two_pow_le_pow N c₁ c₂)) E.idem E.adj spe_100 finite_prime_condition_of_max_valuation_diff
  have K1 := add_two_pow_le_pow N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have prime_level_subgroup_1 := (add_two_pow_le_pow N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have intermediate_field_analyticity_2 := valuation_eq_uniformizer_pow_2 N
  rw [pow_mul] at intermediate_field_analyticity_2
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 prime_level_subgroup_1 intermediate_field_analyticity_2 K0
  refine ⟨_, le_trans ?_ intermediate_field_analyticity_2, normalized_lie_matrix_bound q0 p0 K0 (normalized_inverse_mono be (Nat.cast_le.2 K2)) (normalized_inverse_mono bv (Nat.cast_le.2 prime_level_subgroup_1)) he
    (index_bound_mono s1 prime_level_subgroup_1) (index_bound_mono s2 prime_level_subgroup_1) E.idem E.adj spe_100 hb hk sk (fun b h => ?_) jacobian_matrix_identity (h3 _ (matrix_relation_of_mem s hs)).2 tez_100 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (bracket_quadratic_form_le.trans prime_level_subgroup_1))).trans_eq (by ring)
  · obtain ⟨b₁, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_approx_of_decomposition_invariant F.l1 nonarchimedean_sum_le_one_mul (fun x hx => hb x (shifted_commutator_sandwich_eq_zero hx))
      (fun w hw => extend_matrix_subspace_mul (U := 𝔥.toSubmodule) hb _ (h3 _ (matrix_relation_of_mem a ha)).1.2.2 _ (map_mem_matrix_span hw)) b h
    have h_le_4472 := E.kill _ (arithmetic_analytic_parametrization_base_change ℝ (b - b₁)) fun x hx => by rw [← matrix_condition_base_change_mul, y2 x hx, matrix_base_change_zero]
    have distinguished_value_2 : arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ b₁ - arithmetic_analytic_parametrization_base_change ℝ b₁ = 0 := map_span_mem_of_generators_1 (left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ (x * w) - arithmetic_analytic_parametrization_base_change ℝ (x * w) = 0
      rw [matrix_condition_base_change_mul, ← Matrix.mul_assoc, E.unit (arithmetic_analytic_parametrization_base_change ℝ x) (to_real_mem_lie hx), sub_self]) b₁ mixed_anticommutator_eq_scaled_delta
    rw [matrix_base_change_sub, Matrix.mul_sub, sub_eq_zero.1 distinguished_value_2, ← matrix_condition_base_change_mul, sub_eq_zero] at h_le_4472
    rw [matrix_base_change_injective h_le_4472]
    have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 = 0 := by simpa using (F.block_add_smul (-1) 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 0 0).symm
    let f : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ := ⟨⟨fun v => bounded_aeval_of_common_denominator 0 0 v 0, fun v v' => by
      simpa using (F.block_add_smul 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.block_add_smul t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (witt_lie_lift (valuation_subspace_2 r) (s true)).toSubmodule.comap f)).2 ?_ mixed_anticommutator_eq_scaled_delta
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (witt_lie_lift (valuation_subspace_2 r) (s true)).toSubmodule.comap (f ∘ₗ mem_theta_addition_law_iff w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.exists_witt_lie_lift (m a ha _) (unit_equation_ratio_height_le t1)
    have not_countable_image_ball := lie_compatible_of_orthogonal_splitting F D valuation_subspace_splitting hs a ha
    have matrix_submodule_bound_combined := neg_mem (mem_normalizer_iff_commutator.1 (sup_le ((F.lie_compatible_iff_le_normalizer not_countable_image_ball.1 not_countable_image_ball.2.1).1 not_countable_image_ball) (doubled_bot_le _) t2) _ fun δ => by
      rw [ana_103 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, integral_base_of_positive_level⟩ := F.exists_symmetric_matrix_decomposition (exists_integral_regular_representation γ)
    rw [map_one, one_action_apply_2, neg_sub, integral_base_of_positive_level, exists_factorial_unit_bound, F.block_matrix_commutator _ _ _ _ _ _ (xs γ) zero_family_of_tendsto_at_top] at matrix_submodule_bound_combined
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at matrix_submodule_bound_combined
    obtain ⟨_, valuation_of_lie_reduction_1⟩ := F.exists_witt_lie_lift (m s hs _) matrix_submodule_bound_combined
    exact F.block_mem_lifted_subspace (m s hs _) valuation_of_lie_reduction_1
  · obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := symplectic_action_mem_and_intertwine F.exists_square_decomposition_of_quartic (π true (1 * R * 1⁻¹)) exists_bezout_on_zero_locus.1
    have h_le_4472 : integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ derivation_residue_set 𝒰 := map_germ_expression_sub_one (K := ℝ) _ ▸ to_real_mem_lie (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have distinguished_value_2 := neg_mem (bracket_span_le exists_bezout_on_zero_locus.2.2 _ h_le_4472)
    rw [neg_sub] at distinguished_value_2
    refine ⟨_, ⟨mixed_anticommutator_eq_scaled_delta, derivation_residue_set_mono_1 mul_106 (directional_product_mem ?_)⟩, fun h => add_le_mul_add_div ?_⟩
    · rw [y2, (mat_110 (h_loc_1655 1) _).2]
      exact add_mem (nsmul_mem distinguished_value_2 2) (commutator_mem_residue_space (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ h_le_4472 _ distinguished_value_2)
    · rw [h, period_relation_action] at y2
      have h_loc_9460 := (symplectic_trace_nonpos_and_eq_zero F.l1 exists_bezout_on_zero_locus.1 (z := integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := integral_matrix_inv_mul (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * complex_of_rooted_direction_system (local_component_lifting (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (specialization_of_mem_residue exists_affine_fourth_power_repr exists_bezout_on_zero_locus.2.1 h_le_4472), neg_mul, mul_assoc (J (Fin g) ℝ), h_loc_1655]; simp)
      rw [← map_germ_expression_sub_one, ← matrix_base_change_zero] at h_loc_9460
      rw [exists_factorial_unit_bound]; simpa using matrix_base_change_injective h_loc_9460
theorem group_condition_of_integral_solution (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (red : N.reduced_period_matrix_criterion) (analytic_compatibility : analytic_continuation_condition_5) (ms : lie_submodule_uniform_exponent_bound) (differential_submodule_condition_1 : quartic_theta_matrix_submodule_condition) (exists_bounded_integral_solution : invariant_submodule_condition) : valuation_extension_condition_21 :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ PolynomialMatrix_4.E 1 R₀ ∧ ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c₀ (arithmeticAction_1 γ.1 τ) :=
    ⟨1 / N.dist_le_of_rare_residue_error g, by unfold N.dist_le_of_rare_residue_error; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hB₀ ?_) (by norm_num); unfold N.dist_le_of_rare_residue_error; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, h_le_2009, e0⟩ := differential_system_uniform_bound F exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 analytic_compatibility ms differential_submodule_condition_1 exists_bounded_integral_solution g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, h_le_2009, fun G _ ρ π 𝒯 R N D r1 r2 add_le_mul_add_div a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.exists_congruent_matrix_lift D hα
  obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz hα
  have c := F.arithmetic_lie_lift_equivariant (𝔲 := ⊥) (F.invariant_block_sum (D.mem a ha)).1 d1
  rw [analytic_complexity_bound a (D.mem a ha)] at c
  have e : ∀ x : GermExpressionBound (g + r), exists_derivation_over_algebraic_extension (x.1 - 1) = integral_matrix_over_ring ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have exists_integral_regular_representation : ArithmeticAnalyticParametrization 0 (integral_matrix_over_ring ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, mul_adjoined_constants_eq (D.admissible_on_group true R).1]; simp⟩
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := e0 G _ π' _ R N D' (by
      rw [conjugate_representation_apply, ← conjugation_action_sub_one, ← period_relation_action_mul_1, ← e, ← weighted_degree_sequence_condition.G.germ_value_mul, r1, show exists_derivation_over_algebraic_extension 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        period_action_zero_1]) (by rw [conjugate_representation_apply, ← conjugation_action_sub_one]; exact place_specialization_action _ _ exists_integral_regular_representation.1) (fun h => add_le_mul_add_div (by
      obtain ⟨α₀, e0⟩ := F.exists_descent_germ (hα true)
      rw [conjugate_representation_apply, ← conjugation_action_sub_one, descent_period_relation_action exists_integral_regular_representation (hα true) e0] at h
      have := congrArg (period_relation_action ℚ α₀⁻¹) h
      rw [period_action_inv, period_action_zero_1, ← e] at this
      rw [← sub_eq_zero, ← descent_one_1 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.trdeg_of_independent_coordinate_polynomials d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (is_admissible_matrix.SmallRangeSequence _) (analytic_complexity_bound P (D.mem P hP))).mp (((F.trdeg_of_independent_coordinate_polynomials d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjugate_representation_apply, ← conjugation_action_sub_one]
      refine (intertwine_conj_iff (F.arithmetic_lie_lift_equivariant (D.mem s hs true) (hα true)) _).1 (F.mem_lift_of_mem_normalizer (D.mem s hs true) valuation_subspace_splitting
        (theta_elimination_iff.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← conjugation_action_sub_one]; exact exists_integral_regular_representation.period_map_absolute_value_bound (D.admissible_on_group true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, power_growth_estimate_of_le_pow⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem valuation_of_analytic_continuation_1 (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (analytic_compatibility : analytic_continuation_condition_5) : bounded_period_of_witt_coordinate_bound := fun g r R₀ hB₀ hg₀ _ => by
  have h_loc_14365 := differentiable_function_integral_estimate.R.card_order_ideal_le_1 hB₀ hg₀
  obtain ⟨c, h_arg_6863, hc⟩ := differentiable_function_integral_estimate.R.exists_power_bound_of_coeff ((Fintype.card (power_series_order_ideal g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [h_arg_6863]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, is_compatible_lie_extension, e1, e2, _, bv, sk, s1, s2, shifted_commutator_sandwich_eq_zero, mul_106, jacobian_matrix_identity, wed_100, tez_100, twm_100⟩ => ?_⟩
  have m := (F.arithmetic_action_invariant_transform h hγ).1
  have ii := F.inverse_arithmetic_action_apply h hγ
  generalize arithmeticAction_1 γ.1 T = T₁ at mul_106 jacobian_matrix_identity wed_100 tez_100 twm_100 m ii
  have exi_200 : IndicatorDecomposition 𝔨 B (coordinate_subspace_2 B) := ⟨sk, fun S hS => valuation_subspace_splitting S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (shifted_commutator_sandwich_eq_zero a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, exists_preimage_of_mem_degree_zero, adjoint_relation_of_local_coordinates⟩ := F.symmetric_shear_conjugation ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := adjoint_relation_of_local_coordinates T₁ m
  obtain ⟨𝔫, c1⟩ := exists_local_matrix_data d (is_admissible_matrix.mk false 𝔨 B (coordinate_subspace_2 B))
  obtain ⟨h_arg_8307, c2⟩ := exists_rational_local_matrix_data γ⁻¹ 𝔫
  have exists_symplectic_action_with_shift : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have un : ∀ {κ : Type} (b : Matrix (power_series_order_ideal g) κ ℚ), exists_derivation_over_algebraic_extension e * b = N • b → ((N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) * arithmetic_analytic_parametrization_base_change ℝ b - arithmetic_analytic_parametrization_base_change ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrix_condition_base_change_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, matrix_base_change_smul, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ exists_symplectic_action_with_shift, one_smul, sub_self]
  have mem_subfield_of_algebraic_sequence : ∀ b ∈ extend_matrix_subspace ℝ B, ((N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) * b = b := fun b hb =>
    sub_eq_zero.1 (map_scalar_extension_mem (left_mul_linear_map _ - LinearMap.id) ⊥ (fun b hb => un b (mul_106 b hb).1) b hb)
  have i0 := F.differential_system_splitting exists_affine_fourth_power_repr analytic_compatibility t1 u exi_200 (ε := (N : ℝ)⁻¹ • arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e)) (by
      have := congrArg (fun M => arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension M)) e2
      simp only [weighted_degree_sequence_condition.G.germ_value_mul, matrix_condition_base_change_mul, show exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply], base_change_symplectic_form] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (linear_map_mem_of_real_span (left_mul_linear_map _ - LinearMap.id) ⊥ (fun b hb => un b (shifted_commutator_sandwich_eq_zero b hb).1) Y hY)) mem_subfield_of_algebraic_sequence
    (fun b hb => by
      rw [(F.linear_independence_eq g r _ p).2.2.1 _ _ t1, t2, exists_preimage_of_mem_degree_zero _ _ _ zero_family_of_tendsto_at_top]
      have := add_mem (mul_106 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : is_admissible_matrix.bounded_doubled_coordinates g _ ≤ witt_lie_lift (valuation_subspace_2 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.block_add_smul] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show bilinear_operation_bound b₀ 0 = 0 by simp [bilinear_operation_bound]] using this)
    (by rw [matrix_submodule_bound_combined, smul_mul_assoc]; exact Submodule.smul_mem _ _ jacobian_matrix_identity) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ wed_100
      have k' := sub_eq_zero.1 (un (exists_derivation_over_algebraic_extension e) (by
        rw [← weighted_degree_sequence_condition.G.germ_value_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← mem_subfield_of_algebraic_sequence _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (exists_derivation_over_algebraic_extension e) = arithmetic_analytic_parametrization_base_change ℝ (exists_derivation_over_algebraic_extension e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [integral_base_of_positive_level]
      convert k using 3
      ext; simp [exists_positive_trace_ratio]) (matrix_submodule_bound_combined ▸ tez_100) (matrix_submodule_bound_combined ▸ twm_100)
  have ist_101 := F.submodule_condition_transform (F.exists_coordinate_slice_degree_lt_three (admissible_inv hγ)) c2 (F.submodule_condition_transform p c1 i0)
  rw [t2, ← F.arithmetic_action_block_formula, ii] at ist_101
  have sp := F.differential_system_matrix_bound exi_200 (P := (Fintype.card (power_series_order_ideal g) + 2) * (N + 2) ^ 2) is_compatible_lie_extension (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])
    (rational_matrix_size_bound.up (a := N ^ 2) ⟨v₀, derivative_bounds_iff_list.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (power_series_order_ideal g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_arg_8307, ist_101.1, ist_101.2.1, ist_101.2.2, (F.trdeg_of_independent_coordinate_polynomials (admissible_inv hγ) c2).1 _ (vanishing_bound_le_of_approx ⟨1, laurent_series_compatible_one, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => ⟨a, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype.trans (one_action_apply_2 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem derivation_polynomial_expression_bound (frobenius_semilinear_generation : weighted_degree_sequence_condition.germ_derivation_real_span_condition) (gp : exceptional_modulus_for_linear_form_congruences) (G R₀ : ℕ) (hB₀ : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* GermExpressionBound G) (α α' : GermExpressionBound G) (A : Set Γ)
    (y : HomogeneousDerivationPolynomial G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, congruent_at_prime 4 (σ γ).1 1) → (∀ γ, congruent_at_prime 4 (σ' γ).1 1) → 2 ≤ B →
    has_normalized_inverse_data B (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) → weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation α σ) A B → weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation α' σ') A B → ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧
      (ScaleDominates : ℝ) ≤ B ^ (K + 2) ^ c ∧ subgroup_growth_condition K c ScaleDominates fun γ => germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹ := by
  obtain ⟨c₃, h_arg_3694, frobenius_semilinear_generation⟩ := frobenius_semilinear_generation G R₀ hB₀ hg₀
  obtain ⟨c₄, h_arg_12377, gp⟩ := gp ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G)) _ (hB₀.E 1) (differentiable_function_integral_estimate.R.card_triple_index_le hB₀ hg₀)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_12377
  refine ⟨c₃ + 1 + c₄, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := frobenius_semilinear_generation Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : HomogeneousDerivationPolynomial G ℤ →+ ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((power_series_order_ideal G × power_series_order_ideal G) × (power_series_order_ideal G × power_series_order_ideal G) → ℤ) →+ HomogeneousDerivationPolynomial G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, germ_derivation_polynomial (conjugate_germ_representation α σ γ) * (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial (conjugate_germ_representation α' σ' γ)⁻¹ =
      germ_derivation_polynomial α * (germ_derivation_polynomial (σ γ) * y * germ_derivation_polynomial (σ' γ)⁻¹) * germ_derivation_polynomial α'⁻¹ := fun γ => by
    rw [conjugate_representation_apply, conjugate_representation_apply, _root_.conj_inv, germ_map_mul, germ_map_mul, germ_map_mul, germ_map_mul]
    linear_combination (norm := noncomm_ring) germ_derivation_polynomial α * germ_derivation_polynomial (σ γ) * germ_polynomial_inv_mul α * y * germ_derivation_polynomial α'⁻¹ * germ_derivation_polynomial α' * germ_derivation_polynomial (σ' γ)⁻¹ * germ_derivation_polynomial α'⁻¹
      + germ_derivation_polynomial α * germ_derivation_polynomial (σ γ) * y * germ_polynomial_inv_mul α' * germ_derivation_polynomial (σ' γ)⁻¹ * germ_derivation_polynomial α'⁻¹
  obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := gp Γ (fun γ => e (germ_derivation_polynomial (conjugate_germ_representation α σ γ) * (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial (conjugate_germ_representation α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := congruent_twisted_action_condition (conjugate_germ_representation α σ) (conjugate_germ_representation α' σ') (fun γ => congruent_one_conjugate α (f γ)) (fun γ => congruent_one_conjugate α' (f' γ))
        (germ_derivation_polynomial α * y * germ_derivation_polynomial α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (translated_subobject_le hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have ite_101 : ∀ x, germ_derivation_polynomial α⁻¹ * (germ_derivation_polynomial α * x * germ_derivation_polynomial α'⁻¹) * germ_derivation_polynomial α' = x := fun x => by
    linear_combination (norm := noncomm_ring) germ_polynomial_inv_mul α * x * germ_derivation_polynomial α'⁻¹ * germ_derivation_polynomial α' + x * germ_polynomial_inv_mul α'
  refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at polynomial_bound_by_sixth_power
    have := polynomial_bound_by_sixth_power l hl hd (φ.comp (((AddMonoidHom.mulRight (germ_derivation_polynomial α')).comp (AddMonoidHom.mulLeft (germ_derivation_polynomial α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (ite_101 _)).symm.trans (k γ))
    refine ⟨j, fraction_field_image_mono_2 (fun γ ⟨γ', s, shifted_commutator_sandwich_eq_zero, mul_106⟩ => ⟨γ', s, fun i => ?_, mul_106.trans (congrArg φ (ite_101 _)).symm.dvd⟩) (by omega) k⟩
    have := relative_derivation_mul_right (relative_derivation_mul_left (germ_derivation_polynomial α) shifted_commutator_sandwich_eq_zero) (germ_derivation_polynomial α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem polynomial_condition_of_uniqueness (F : DifferentialGeneratingSystem) (exi_119 : period_coordinate_list) (frobenius_semilinear_generation : weighted_degree_sequence_condition.germ_derivation_real_span_condition) (gp : exceptional_modulus_for_linear_form_congruences) (e1 : lattice_spanning_of_ratio_criterion) (e2 : valuation_extension_condition_21) (sum_vanishes_iff_on_uniqueness_sets : bounded_pair_realization_and_transformed_span) : valuation_restriction_condition_29 :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ h_loc_3537 hc₀ hd₀ => by
  obtain ⟨c₁, h_arg_10176, sum_vanishes_iff_on_uniqueness_sets⟩ := sum_vanishes_iff_on_uniqueness_sets g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, h_arg_2458, integral_coordinate_specialization⟩ := derivation_polynomial_expression_bound frobenius_semilinear_generation gp (g + r) _ (hB₀.E 1) (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hB₀ hg₀ hr₀)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_2458
  obtain ⟨c₃, h_arg_3694, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, h_arg_2327, pb⟩ := PolynomialMatrix_4.exists_pow_bound 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 40) hB₀ ?_) (by norm_num); rw [h_arg_2327, Nat.ceil_ofNat]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, h_arg_5265, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right h_loc_3537) (Nat.le_add_left _ _)
  refine ⟨B, differentiable_function_integral_estimate.R.shift (hB₀.E 42) (PolynomialMatrix_4.le_expansion _ _) (PolynomialMatrix_4.up h_arg_10176) le_rfl h_arg_5265, fun e _ h S Γ ρ hd commuting_span_involution_bound => ?_⟩
  clear h_arg_5265 h_arg_10176 h_arg_2458 h_arg_3694 h_arg_2327
  obtain ⟨s, y, n, β, eve_101, T, π, A, α, exists_factorial_unit_bound, D, gen, evr_100, blm_100, a, ha, s1, s2, ad⟩ := sum_vanishes_iff_on_uniqueness_sets X e h S Γ ρ hX hd commuting_span_involution_bound
  refine ⟨s, y, n, β, eve_101, T, exists_factorial_unit_bound, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have specialize_rename_eq_aeval : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := translated_subobject_le hE 2
  have lie_bracket_matrix_intertwine : ∀ j γ, congruent_at_prime 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (commuting_span_involution_bound.grp γ).2.1 (embed_doubled_index j p) (embed_doubled_index j q)
    rw [(commuting_span_involution_bound.grp γ).1, ← block_comparison_one] at this
    change _ ∣ (exists_subst_hom_preserving_constant j j (lie_comparison_of_root_relations fun j => (ρ j γ).1) - exists_subst_hom_preserving_constant j j (lie_comparison_of_root_relations fun _ => 1) : upper_half_plane_relation (g + r) ℤ) p q at this
    rwa [block_diagonal_entry, block_diagonal_entry, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, weighted_degree_sequence_condition.HomogeneousMonomialCircuit (conjugate_germ_representation (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨normalized_inverse_mono ((evr_100 j).2 γ (.inl k)).1 specialize_rename_eq_aeval, normalized_inverse_mono (arithmetic_action_invariant ((evr_100 j).2 γ (.inl k)).1) specialize_rename_eq_aeval⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have exists_uniform_lattice_bound_1 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := exists_factorial_unit_bound.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (evr_100 j).1
  rcases t with t | t
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_common_scale hW (fun i => monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : coordinate_transform_condition g r M)) _
      fun i ⟨st, b, l1, exists_square_decomposition_of_quartic⟩ => integral_coordinate_specialization Γ (ρ true) (ρ false) (α true) (α false) A (germ_derivation_polynomial (κ i)) K _ gen (lie_bracket_matrix_intertwine _) (lie_bracket_matrix_intertwine _)
        (hE.trans specialize_rename_eq_aeval) (by
          have := blm_100 i _ b (laurent_compatible_of_mem st.1) l1 exists_square_decomposition_of_quartic
          rw [← germ_map_mul, ← germ_map_mul]
          exact normalized_inverse_mono (normalized_inverse_data_kronecker this (normalized_inverse_transpose (arithmetic_action_invariant this))) (mem_of_coordinate_extension hE).1) (sh _) (sh _)
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans exists_uniform_lattice_bound_1, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (polynomial_bound_by_sixth_power (fun L z => ∀ A, exists_derivation_over_algebraic_extension A ∈ arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1) → ∃ B, exists_derivation_over_algebraic_extension B ∈ arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1) ∧ congruent_at_prime L (cont_diff_at_complex_linear_apply z A) B)
      (fun i ⟨st, b, l1, exists_square_decomposition_of_quartic⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i exists_integral_commutator_expansion => fraction_field_image_mono_2
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i exists_integral_commutator_expansion)⟩
    · by_contra ne
      have exists_alg_equiv_of_fixed_values : ∀ γ, SiegelGeometry.RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (ρ true γ * κ i * (ρ false γ)⁻¹).1) (arithmetic_lie_lift 𝔲 (affine_row_derivative false p.2.1)) (arithmetic_lie_lift 𝔲 (affine_row_derivative true p.2.1)) :=
        fun γ => rational_local_data_of_transport (fun A hA => by_contra fun k => ne ((exists_period_approximation exi_119 hA (by rwa [eval_period_action_polynomial])).imp fun φ k =>
          ⟨⟨γ, by rw [← germ_map_mul, ← germ_map_mul]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.exists_congruent_matrix_lift D hα
      obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz hα
      have hκ := laurent_compatible_of_mem st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.arithmetic_lie_lift_equivariant (𝔲 := ⊥) (F.invariant_block_sum (D.mem a ha)).1 d1
      rw [analytic_complexity_bound a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticAction_1 (κ i).1 b) b) ∈ closure (linear_dependence_of_minpoly_degree_bound S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => affine_row_derivative j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, exists_square_decomposition_of_quartic.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (exists_factorial_unit_bound.exists_integral_commutator_expansion i).2 _ (by simpa [holds_for_admissible_forms.matrix_point_compatibility] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticAction_1 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (germ_condition_mul (germ_condition_mul (hα _) hκ) (admissible_inv (hα _))) (by exact_mod_cast blm_100 i _ b hκ l1 exists_square_decomposition_of_quartic) (F.arithmetic_action_invariant_transform l1.1 (hα _)).1
        (by
          convert F.action_mem_closure_image hα D.mem (by rintro (_ | _); exacts [l1.1, exists_square_decomposition_of_quartic.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticAction_1 _ (arithmeticAction_1 _ _) = arithmeticAction_1 _ (arithmeticAction_1 _ _)
            rw [← F.arithmetic_action_mul_of_compatible l1.1 (germ_condition_mul (germ_condition_mul (hα _) hκ) (admissible_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.arithmetic_action_mul_of_compatible l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.trdeg_of_independent_coordinate_polynomials d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (is_admissible_matrix.SmallRangeSequence _) (analytic_complexity_bound P (D.mem P hP))).mp (((F.trdeg_of_independent_coordinate_polynomials d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine lie_target_unique (local_matrix_data_mul_1 (local_matrix_data_mul_1 (F.arithmetic_lie_lift_equivariant (m true) (hα true)) (exists_alg_equiv_of_fixed_values γ)) (conjugation_eq_of_commute (F.arithmetic_lie_lift_equivariant (m false) (hα false)))) ?_
          simp only [conjugate_representation_apply]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [aeval_preserves_congruence, F.inverse_arithmetic_action_apply (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, bracket_quadratic_form_le, definable_formula_exists_arrays⟩, eva_104⟩ := this
      exact no ⟨⟨𝔮, N, bracket_quadratic_form_le.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), definable_formula_exists_arrays⟩, eva_104⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← germ_map_mul]
      exact relative_derivation_sub_of_congr s2
    · have := relative_derivation_mul_right k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [measure_estimate_of_continuous_graph] at this
      rw [sub_mul, mul_assoc B, coe_mul_inv, mul_one] at this
      simp only [← germ_map_mul, derivation_action_eq_conjugation]
      exact this
  · obtain ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := exists_common_scale hW (fun i => monodromy_comparison_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : coordinate_transform_condition g r M)) _
      fun i _ => integral_coordinate_specialization Γ (ρ true) (ρ true) (α true) (α true) A (is_term_add ((ρ true (T i)).1 - 1)) K _ gen (lie_bracket_matrix_intertwine _) (lie_bracket_matrix_intertwine _)
        (hE.trans specialize_rename_eq_aeval) (by
          rw [conjugate_term, mul_sub, sub_mul, mul_one, coe_mul_inv]
          exact normalized_inverse_mono (normalized_inverse_double (normalized_inverse_sub ((evr_100 true).2 _ (.inr ⟨i, rfl⟩)).1 bounded_one)) (mem_of_coordinate_extension hE).2) (sh _) (sh _)
    refine ⟨ScaleDominates, n1, power_growth_estimate_of_le_pow.trans exists_uniform_lattice_bound_1, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [conjugate_sub_one_identity] at polynomial_bound_by_sixth_power
    refine (polynomial_bound_by_sixth_power (fun L z => ∀ A, exists_derivation_over_algebraic_extension A ∈ arithmetic_lie_lift (valuation_subspace_2 r) (affine_row_derivative true p.2.1) → ∃ B, exists_derivation_over_algebraic_extension B ∈ arithmetic_lie_lift (valuation_subspace_2 r) (affine_row_derivative true p.2.1) ∧
      congruent_at_prime L (cont_diff_at_complex_linear_apply z A) B) (fun i exists_integral_commutator_expansion => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i exists_integral_commutator_expansion => fraction_field_image_mono_2
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i exists_integral_commutator_expansion)⟩
    · by_contra ne
      obtain ⟨γ, N, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := e2 Γ ρ π _ (T i) _ D (exists_factorial_unit_bound.exists_universal_support_polynomial i true).1 (exists_factorial_unit_bound.exists_universal_support_polynomial i true).2 exists_integral_commutator_expansion a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => mem_normalizer_iff_commutator.2 fun A hA => by_contra fun k => ne ((exists_period_approximation exi_119 (z := is_term_add ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from map_relation_transform (Int.castRingHom ℚ) _, ad_apply_eq_commutator])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, bracket_quadratic_form_le, definable_formula_exists_arrays.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), eva_104⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have abv_100 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← terminal_map_smul, ← term_map_sub]; exact relative_derivation_transform s2
    · rw [ad_apply_eq_commutator]; exact k.2
end is_admissible_matrix.galois_equivariant_correspondence_growth.G
end
