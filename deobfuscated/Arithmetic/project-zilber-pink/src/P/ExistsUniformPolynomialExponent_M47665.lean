import P.ProjectionEqOfBracketEqZero_M82182
import P.EliminationOnChartOverlap_M92966
import P.DifferentiableGermMul_M43486

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
open Matrix finite_scale_index.W.IntegralLinearIndependence
open W (BoundedAlgebraicInteger)
theorem polynomial_growth_of_power_product {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {n : ℕ} (_ : n ≤ valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 30 valuation_filtration_piece) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
theorem polynomial_growth_of_nested_product {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {n c₁ : ℕ} (_ : n ≤ valuation_filtration_piece) (_ : c₁ ≤ valuation_filtration_piece) : PolynomialMethods.polynomial_differential_condition_11.Int_100 (PolynomialMethods.A 30 valuation_filtration_piece) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + def_100 n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [def_100, evr_100]
  repeat' first | (with_reducible first | apply PolynomialMethods.polynomial_differential_condition_11.theta_polynomial_criterion definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.pm definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.exists_finite_exceptional_valuation_set definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.analytic_composition_bound definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.ana_101 definable_vector_combination | exact PolynomialMethods.polynomial_differential_condition_11.projection_eq_of_bracket_eq_zero definable_vector_combination | apply PolynomialMethods.polynomial_differential_condition_11.exists_factorial_unit_bound definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | (apply PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound; assumption) | assumption) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
end finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
namespace finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
open Matrix finite_scale_index.W.IntegralLinearIndependence
open W (BoundedAlgebraicInteger)
theorem exists_uniform_polynomial_exponent_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {n c₁ : ℕ} (h0 : n ≤ valuation_filtration_piece) (h1 : c₁ ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 32 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_exponential_counting_parameters n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := PolynomialMethods.polynomial_differential_condition_11.exists_bounded_power_majorant definable_vector_combination (polynomial_growth_of_power_product definable_vector_combination h0)
  obtain ⟨b, s₂, hb⟩ := PolynomialMethods.polynomial_differential_condition_11.exists_bounded_power_majorant definable_vector_combination (polynomial_growth_of_nested_product definable_vector_combination h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination s₁ s₂, fun Δ B constantZero_1 => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (adjoint_conjugate_bracket_coordinates n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [adjoint_conjugate_bracket_coordinates]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ adjoint_conjugate_bracket_coordinates n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
namespace finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
open Matrix finite_scale_index.polynomial_differential_condition_15.K
open W (BoundedAlgebraicInteger bounded_complex_family coordinate_set_bound_1 differential_anticommutes_with_action exists_auxiliary_polynomial_degree_bound)
set_option maxSynthPendingDepth 3 in
theorem exists_bounded_continuation_constant {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (exists_integral_commutator_expansion : unit_valuation_locus_realization) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) {n : ℕ} (h0 : n ≤ valuation_filtration_piece) (li : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_condition_1 => h n) c) :
    ∃ c ≤ PolynomialMethods.A 32 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_hypothesis => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := exists_uniform_polynomial_exponent_1 definable_vector_combination h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ exi_145 h_arg_13333 E r' u β Q S B constantZero_1 hβ hQ matrix_transform_bound_mono_1 valuation_int_eq_one_of_not_dvd_1 sp hS => ?_⟩
  clear h2
  obtain ⟨cd, ch⟩ := ex exists_integral_commutator_expansion hβ
  obtain ⟨-, M0, lie_word_functional_list, wei_121, wr'⟩ := E.pos
  have en : differential_anticommutes_with_action D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans exi_145
  have witt_linear_map := fun J => (pr D M w r z β J M0 lie_word_functional_list E.exists_valuation_comparison_family hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left exi_145 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have int_109 : (differential_anticommutes_with_action D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * 1) ≤ adjoint_conjugate_bracket_coordinates n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : differential_anticommutes_with_action D + 1 ≤ adjoint_conjugate_bracket_coordinates n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans int_109
  have hermitian_coordinate_derivation : Δ + 1 ≤ adjoint_conjugate_bracket_coordinates n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans int_109
  obtain ⟨V, complex_coordinate_admissibility, h_loc_14134, hV⟩ := nu Δ B constantZero_1
  obtain ⟨V₀, h_arg_11949, h_arg_8386, h_ne_zero_1096⟩ := nu Δ 0 le_rfl
  generalize adjoint_conjugate_bracket_coordinates n Δ = Z at int_109 eZ hermitian_coordinate_derivation complex_coordinate_admissibility h_arg_11949
  have coordinate_image : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have exi_122 : ∀ V : ℝ, 0 ≤ V → 0 ≤ def_100 n V := fun V h => by unfold def_100 evr_100; positivity
  have h_le_6822 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := exi_122 V₀ h_arg_8386
    rw [add_zero] at h_ne_zero_1096
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans h_ne_zero_1096))) hQ
  have mZ : w * (differential_anticommutes_with_action D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (differential_anticommutes_with_action D + 1) + 1 := Nat.succ_pos _
  have h_loc_1966 := Nat.mul_le_mul coordinate_image mZ
  have hermitian_lie_basis_element : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul coordinate_image ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.scalar_eq_zero_of_tangent_relation β hβ _ (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, lift_compatibility_of_intertwining⟩ := exists_bounded_integral_realization ch E matrix_transform_bound_mono_1 (fun y m => ⟨t0 y m, fun i => W.IntegralLinearIndependence.mono (ht y m i) h_loc_14134⟩) hΔ int_109 (by omega) complex_coordinate_admissibility en hI
    rZ eZ fun J => (witt_linear_map J).1.1
  have mul_ad_eq_zero_of_weights := Nat.mul_le_mul coordinate_image (Nat.mul_le_mul coordinate_image d1)
  have transform_polynomial_pair : ∀ i, D.OrthogonalTripotentDecomposition M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have mollify_support_and_fderiv := E.dim M _ _ _ M0 transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1
  have vanish_of_mul_vec_eq_zero := constantZero_1.trans h_loc_14134
  have commuting_span_involution_bound : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans complex_coordinate_admissibility
  have half_support_integral : 1 ≤ V := Nat.cast_one.symm.trans_le (commuting_span_involution_bound (by omega))
  have mem_range_iff_mul_vec_eq : ((w * (differential_anticommutes_with_action D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have eventually_weighted_matrix_condition : ((w * (w * (differential_anticommutes_with_action D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_loc_1966).trans (by push_cast; gcongr)
  have h_loc_23216 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 mollify_support_and_fderiv).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (commuting_span_involution_bound (by omega)) ((pow_le_pow_left₀ (by positivity) (commuting_span_involution_bound (by omega)) _).trans (pow_le_pow_right₀ half_support_integral
      (Nat.pow_le_pow_left exi_145 2))) (by positivity) vanish_of_mul_vec_eq_zero) ((pow_le_pow_left₀ (by positivity) (add_le_add eventually_weighted_matrix_condition le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * evr_100 (n + 2) V + V)) := by unfold evr_100; positivity
  have p2 : B ≤ (V * V + 1) * V := h_loc_14134.trans (le_mul_of_one_le_left vanish_of_mul_vec_eq_zero (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : complex_coordinate_condition D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (differential_anticommutes_with_action D + 1) + 1) + w * k' ≤ Q → (∀ j, lowering_eq_inv_smul_raising M w k' S t (g · j) (def_100 n V) ∧ D.OrthogonalTripotentDecomposition M (w * (w * (differential_anticommutes_with_action D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, BoundedAlgebraicInteger B (s * u y i)) → ∀ j, BoundedAlgebraicInteger ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 le_one_sub_inv_mul ⟨y, hy, i, iterate_two_pow_le_ack⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic⟩ := li D r M w z Δ exi_145 h_arg_13333 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (exi_122 V vanish_of_mul_vec_eq_zero)
      ⟨matrix_transform_bound_mono_1.1, fun k l => matrix_transform_bound_mono_1.2 k (l.trans a2)⟩ transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, evr_100, blm_100⟩ := le_one_sub_inv_mul y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact elimination_on_chart_overlap (i := i) evr_100 fun l => blm_100 _) ⟨y, hy, fun o => iterate_two_pow_le_ack ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.IntegralLinearIndependence.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, analytic_at_of_local_condition, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [exists_square_decomposition_of_quartic y (matrix_transform_bound_mono_1.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := exi_122 V vanish_of_mul_vec_eq_zero
    have := commuting_span_involution_bound (a := Δ) (by omega)
    exact W.IntegralLinearIndependence.mono (dot_singleton_coordinate (l1 j) (u := s • u y) hs) (le_trans (add_le_add h_loc_23216 (add_le_add (by gcongr) h_loc_14134))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have matrix_transform_complexity : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, blo_104⟩ := E.scalar_eq_zero_of_tangent_relation β hβ y hy
    blo_104 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have finite_of_separating_valuations : ∀ i, D.OrthogonalTripotentDecomposition M (w * (w * (differential_anticommutes_with_action D + 1) + 1)) fun y => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact orthogonal_decomposition_pow (E.exists_valuation_comparison_family i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1)) (fun y i => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1)) (w * (differential_anticommutes_with_action D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (commuting_span_involution_bound rZ).trans (le_self_pow₀ half_support_integral n.succ_ne_zero)) (by omega) (fun i => ⟨⟨finite_of_separating_valuations i, fun y m => by
      rw [← mul_pow]
      exact W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow (ht y m i) _) ((mul_le_mul mem_range_iff_mul_vec_eq h_loc_14134 constantZero_1 (by positivity)).trans (le_add_of_nonneg_left p1))⟩, finite_of_separating_valuations i⟩)
    (fun y hy => (matrix_transform_complexity y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (matrix_transform_complexity x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (differential_anticommutes_with_action D + 1) → Fin r) (fun y J => exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (commuting_span_involution_bound rZ) _).trans (pow_le_pow_right₀ half_support_integral (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (commuting_span_involution_bound coordinate_image) (by unfold evr_100; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), orthogonal_decomposition_pow (witt_linear_map J) w⟩)
    (fun y hy => (E.scalar_eq_zero_of_tangent_relation β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, lift_compatibility_of_intertwining J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, matrix_transform_bound_mono_1, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => coordinate_derivative_of_simple_root m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J
end finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
namespace finite_scale_index.polynomial_differential_condition_15
open Matrix MvPolynomial
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion valuation_subring_cover_condition valuation_comparison_at_level derivation_field_condition exists_common_zero_with_prescribed_values intermediate_field_valuation_condition_19
theorem continuation_quadratic_bound (h_arg_272 : unit_valuation_locus_realization) (n₀ : ℕ) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_condition_1 => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ h_exists_127 h_le_8461 hE k r' n u h g k' S B hB0 hS hu hli hg h_loc_23285 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : differential_anticommutes_with_action D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_arg_272 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ differential_anticommutes_with_action D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantH_1 : ∀ j, D.OrthogonalTripotentDecomposition M k' (g · j) := fun j => (hg j).1
  choose directional_valuation_bounds idempotent_1 using fun j => (hg j).2
  let H : complex_coordinate_condition D.n ℝ → Fin n → ℂ := fun y j => directional_valuation_bounds j ⬝ᵥ u y
  have h_loc_9366 : ∀ j, D.OrthogonalTripotentDecomposition M k (H · j) := fun j => tripotent_decomposition_dot_product hu (directional_valuation_bounds j)
  have finite_place_matrix_height : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => idempotent_1 j y hy
  have h_ne_zero_784 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => finite_place_matrix_height y hy ▸ (h_loc_23285 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_loc_23285 y hy).2
    exact ⟨t, fun i => by rw [ht, finite_place_matrix_height y hy]; rfl⟩
  have finite_family_of_valuation_bound : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, BoundedAlgebraicInteger B (t * u y l) := fun y => (hH y y.2).1.2
  have polynomial_growth_of_matrix_bounds : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, BoundedAlgebraicInteger B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (IntegralLinearIndependence.exists_bounded_local_ideal_expansion : BoundedAlgebraicInteger B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose exists_injective_matrix_extension h_le_3305 finite_family_of_valuation_bound using finite_family_of_valuation_bound
  choose tg h_arg_7264 polynomial_growth_of_matrix_bounds using polynomial_growth_of_matrix_bounds
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2)
  have h_le_1608 : ∀ p q, BoundedAlgebraicInteger (B + B) (R p q) := by
    intro p q
    show BoundedAlgebraicInteger (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (exists_injective_matrix_extension p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact IntegralLinearIndependence.exists_bounded_local_ideal_expansion
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact IntegralLinearIndependence.mul (polynomial_growth_of_matrix_bounds _ _) (finite_family_of_valuation_bound _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using IntegralLinearIndependence.root_weight_of_positive_form (IntegralLinearIndependence.mul (polynomial_growth_of_matrix_bounds p.1 p.2.2) (finite_family_of_valuation_bound p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact IntegralLinearIndependence.exists_bounded_local_ideal_expansion
  let V : ((Fin n × Fin r') → ℂ) → complex_coordinate_condition D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_loc_5932 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * exists_injective_matrix_extension p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => directional_valuation_bounds q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_loc_5932]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * exists_injective_matrix_extension p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hlo_136 := IntegralLinearIndependence.integral_linear_independence (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_le_1608 hrank x₀ hx₀
  obtain ⟨v, ⟨h_mem_2323, h_loc_12225⟩, y₂, hy₂, j₂, h_ne_zero_1148⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, BoundedAlgebraicInteger (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v wed_100 => show v ∈ Z from hc v wed_100) hlo_136
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_ne_zero_784 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_loc_12097 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_mem_2323 (⟨y, hy⟩, i, j)
      rw [h_loc_5932] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_arg_7264 ⟨y, hy⟩ hg0) (h_le_3305 ⟨y, hy⟩))
      · exact h4
  have h_loc_4486 : ∀ j, D.OrthogonalTripotentDecomposition M k (V v · j) := fun j => tripotent_decomposition_dot_product hu (fun l => v (j, l))
  have h_loc_13280 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.OrthogonalTripotentDecomposition M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      tripotent_decomposition_sub_1 (tripotent_decomposition_mul_1 (constantH_1 i) (h_loc_4486 j)) (tripotent_decomposition_mul_1 (constantH_1 j) (h_loc_4486 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_loc_12097 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : complex_coordinate_condition D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_le_8158 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have exc_101 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_loc_13280 y hy i j
      rw [ht i, ht j] at h5
      have abv_100 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 abv_100).resolve_left exc_101
    have exists_homogeneous_specialization : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_le_8158 y hy hgy]; ring
    have h_loc_17746 : D.DifferentiablePointGerm (fun y => 1 + m y) := differentiable_germ_add D (differentiable_point_germ_const_1 D 1)
      (differentiable_germ_sub D (differentiable_germ_mul_2 D (h_loc_9366 i).1.1 (h_loc_4486 j).1.1) (differentiable_germ_mul_2 D (h_loc_9366 j).1.1 (h_loc_4486 i).1.1))
    rcases hE.valuation_bound_of_matrix_estimates k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantH_1 l₁) (constantH_1 l₁) h_loc_17746 exists_homogeneous_specialization with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have spe_100 : m y₁ = 0 := h_le_8158 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + spe_100
  obtain ⟨ψ, hψ, h_loc_7902⟩ := exists_factor_of_proportional_coordinates D H (V v) (fun j => (h_loc_9366 j).1.1) (fun j => (h_loc_4486 j).1.1) h_ne_zero_784
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_ne_zero_1148 (by rw [h_loc_7902 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.valuation_bound_of_matrix_estimates k (V v · j₂) (H · j₂) ψ (h_loc_4486 j₂) (h_loc_9366 j₂) hψ (fun y hy => h_loc_7902 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_1148
      rw [h_loc_7902 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact IntegralLinearIndependence.mono (h_loc_12225 (j, l)) (quadratic_parameter_estimate_1 n₀ D.n (differential_anticommutes_with_action D) Δ M k n r' B hB0 h_exists_127 (hde.trans h_exists_127) h_le_8461 hr')
    · intro y hy j
      rw [idempotent_1 j y hy, ← hc y hy]
      exact (h_loc_7902 y hy j).symm
theorem analytic_continuation_norm_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (b : unit_valuation_locus_realization) {n : ℕ} (_ : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_condition_1 => h n) c := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, continuation_quadratic_bound b n⟩
theorem continuation_norm_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (b : unit_valuation_locus_realization) (p : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) {n : ℕ} (h : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 37 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : W.analytic_continuation_hypothesis => h n) c :=
  PolynomialMethods.polynomial_differential_condition_11.image_kernel_factorizations (j := 32) (k := 5) (finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates.exists_bounded_continuation_constant (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) b p (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound h) (analytic_continuation_norm_estimate definable_vector_combination b h))
end finite_scale_index.polynomial_differential_condition_15
