import P.DifferentialIntegralConditionOfTrace_M35198
import P.ExistsPositiveTraceRatio_M89270
import P.CartierOperator_M99543
import P.PadicComplexValuationPartialDeriv_M97688
import P.GermBoundOfLieStructureConstants_M21195
import P.MatrixCongruenceDegreeBound_M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_3476 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_4446 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_1769 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_9943 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
theorem finite_family_of_trace_nondegeneracy (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) (w : measure_family_condition) (h : differential_independence_1) {D₀ H₀ : IsHypersurfacePresentation} {t₀ φ₀ h_loc_16503 c₀ q} (Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ h_loc_16503 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : valuative_differential_condition D₀) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds t₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds H₀).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds φ₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n))))) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 34) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun k => ∀ W D ι l, AffineRelationSystem n W D → bounded_presentation_embedding D₀ D ι W W → IntegralMatrixLift ι l t₀ → ∃ H φ ψ ι',
      LieStructureConstants n (W ^ k) D H l φ ψ (exists_positive_trace_ratio ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ bounded_presentation_embedding H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ matrix_sequence_congruence D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.adjoint_commutator_estimate b s₀)).elim⟩
  obtain ⟨⟨h_loc_19141, h_arg_8173⟩, ⟨M, d₀⟩, ⟨R, z⟩, h_arg_2744⟩ := PolynomialMethods.W.AnalyticPolynomial_2.rational_bound_of_scaled_adjoint_pair Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨curve_point_vanishing_of_fiber_hypotheses, h⟩, integer_ring_criterion_of_saturation, w⟩ := h_arg_2744 _ (.inl rfl) h₀, h_arg_2744 _ (.inr rfl) Y.exists_denominator_dual_derivation_basis, theta_level_of_differential_independence h n, exists_matrix_bound_of_wronskian w n
  obtain ⟨i, h_arg_4810, ist_101, ite_101⟩ : ∃ i : ℕ, PolynomialMethods.FiniteVariableFamily.EtaleSolution (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .transfer_definable_iff_from_distinguished_model le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (curve_point_vanishing_of_fiber_hypotheses + 1) * (integer_ring_criterion_of_saturation + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := IntegralMatrixLift.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, frame_residual, prime_degree_bounds_map_cast_int_matrix⟩ := period_domain_galois_compatibility Y tt b xl ⟨p1, p2⟩ count_le_succ_height_mul_pi sp
  obtain ⟨Λ, e, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := exists_uniform_etale_bound Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm frame_residual prime_degree_bounds_map_cast_int_matrix
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := add_two_pow_le_pow (b := 0) t le_rfl W.zero_le
  have differential_subsystem_condition : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (le_pow_of_le_exponent t le_rfl)
  have dl := matrix_condition_mono a3 ((u _).trans (pow_le_pow_of_two_le (j := i) t (by omega)))
  have dp := matrix_condition_mono (sat _ _ _ projection_eq_of_bracket_eq_zero) ((u _).trans (pow_le_pow_of_two_le (j := i) t (by omega)))
  have differential_system_pairing := matrix_condition_mono (sat _ _ _ (e ▸ det_den_mul_1 b.1 d₀)) (((Nat.mul_le_mul_left W (le_pow_of_le_exponent t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (pow_le_pow_of_two_le (j := i) t (by omega)))
  have twm_100 := (inv_le_iff_one_le_mul₀ Y.q0).1 (ist_101.2.trans differential_subsystem_condition)
  have adjoint_conjugate_bracket_coordinates : exists_positive_trace_ratio ι *ᵥ c₀ ∈ span ℝ (integral_matrix_candidates D l (W ^ i)) := (span_le (p := comap (exists_positive_trace_ratio ι).mulVecLin (span ℝ (integral_matrix_candidates D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, d⟩ := rational_cast_mul_vec_eq b.1
    have a3 := transformed_vector_mem tt b xl a1
    have m := Y.pow_mul_mem_of_span_mul_le base_point_mem_1
    have v := pullback_quadratic_form_eq_dim_mul s₀ o.2.1 b (exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ + c₀) (projective_line_zero_count a)
    have m' := (matrix_reduction_of_auxiliary_bounds (b.2.2.2.1 _ m.1)).dot_mul_vec_nonneg_of_mem (exists_positive_trace_ratio ι *ᵥ projective_line_zero_count a)
    rw [quadratic_form_eq_neg_dot_product, quadratic_form_eq_neg_dot_product, quadratic_form_of_zero_bracket (v := projective_line_zero_count a) (a1.2 _ m.2)] at v
    change exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 com_109.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg cartier_operator_of_perfect_field e).trans
      ((real_coordinate_scaling _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (lifted_matrix_mul_vec ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((quadratic_form_of_zero_bracket ((smul_mem _ (k : ℝ) a3).2 _ ((trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ m.2)))).symm.trans (approximate_quadratic_form_smul_diag _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (sq_le_pow_add_of_le_pow o.exists_rescaled_parameter_bounds k.cast_nonneg ((Nat.cast_le.2 shifted_commutator_sandwich_eq_zero).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (valuation_eq_uniformizer_pow_2 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (nat_cast_le_pow_of_le o.1 o.exists_rescaled_parameter_bounds) (nat_cast_le_pow_of_le le_rfl o.exists_rescaled_parameter_bounds) R.cast_nonneg)))) m').trans (pow_le_restrict_scalars o.exists_rescaled_parameter_bounds (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace differential_subsystem_condition := ist_101.1.trans differential_subsystem_condition
  rw [pow_mul]
  generalize W ^ i = W at o differential_subsystem_condition dl dp differential_system_pairing twm_100 adjoint_conjugate_bracket_coordinates
  obtain ⟨x, m, exists_rational_intertwiner_of_weight_vanishing⟩ := h W D l _ o Λ.i dl (ScaledAdjointPair_1.pow_mul_mem_of_span_mul_le Λ base_point_mem_1)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow curve_point_vanishing_of_fiber_hypotheses.succ_ne_zero W)) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨y, m', rfl⟩ := ScaledAdjointPair_1.lie_bracket_intertwining Λ m.1 m.2
  obtain ⟨k, com_109, exi_145⟩ := ScaledAdjointPair_1.exi_145 Λ dp twm_100 m'
  have tez_100 := Nat.le_self_pow (by omega : 3 + (curve_point_vanishing_of_fiber_hypotheses + 1) * (integer_ring_criterion_of_saturation + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have bounded_polynomial_projection := (scaled_ball_mean_le_integral hn (o.2.2.2.trans tez_100) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (curve_point_vanishing_of_fiber_hypotheses + 1), ← smul_mem_iff _ com_109, ← ScaledAdjointPair_1.intertwine_and_conjugate_hom Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact exi_145 _ v a) (apply_mem_span_image_of_mem_span (k • (exists_positive_trace_ratio ψ).mulVecLin)
      (span_height_vectors_eq_top B (mem_top (x := exists_positive_trace_ratio φ *ᵥ u))))).trans
    (Nat.cast_le.2 (pow_le_pow_of_two_le (o.2.2.2.trans tez_100) (Nat.le_succ _)))
  replace tez_100 := tez_100.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono tez_100, ⟨hn, Λ.S.hom.1, bounded_polynomial_projection, o.2.2.2.trans tez_100⟩, d1, sat _ _, matrix_condition_mono dp tez_100, matrix_condition_mono dl tez_100,
    differential_subsystem_condition.trans (Nat.cast_le.2 tez_100), twm_100.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 tez_100) Y.q0.le), candidate_span_mono tez_100 adjoint_conjugate_bracket_coordinates⟩, e,
    eval_eq_zero_of_aeval_eq_zero_of_indep _ _ (matrix_condition_mono differential_system_pairing tez_100) bounded_polynomial_projection⟩
theorem matrix_independence_of_differentials (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) (w : measure_family_condition) (z : differential_independence_condition_1) (cn : polynomial_system_hypothesis_1) (h : differential_independence_1) : matrix_independence_condition_15 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.scaled_mul_mem_filtration
  have Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ ((q • scaled_mul_mem_filtration H₀.L ℚ)⁻¹ * (φ₀ᵀ * scaled_mul_mem_filtration D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (killing_det_ne_zero H₀.mem)).isUnit)⟩
  have h_loc_19141 := (PolynomialMethods.W.AnalyticPolynomial_2.rational_bound_of_scaled_adjoint_pair Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, curve_point_vanishing_of_fiber_hypotheses, c⟩ := finite_family_of_trace_nondegeneracy count_le_succ_height_mul_pi sp w h Y tt s₀ n, lie_structure_norm_bound w h cn n, germ_bound_of_lie_structure_constants w z n
  refine ⟨(2 * c1 + 1) * (c2 + curve_point_vanishing_of_fiber_hypotheses + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := fixes_vectors_of_stabilizer i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := bounded_embedding_mul_1 (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : IntegralMatrixLift (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (exists_adjoin_coeffs_of_valuation_cover.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + curve_point_vanishing_of_fiber_hypotheses + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + curve_point_vanishing_of_fiber_hypotheses + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (pow_le_pow_of_two_le (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (pow_le_pow_of_two_le (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨matrix_condition_mono r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (involution_and_ordered_iso Y tt e' xl).1, matrix_condition_mono I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans mem_subfield_of_algebraic_sequence⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (triple_sub_one_mul_eq_zero _ (by omega))⟩, fun γ m e => (I.exists_residue_specialization (v.1 m) e).imp fun _ a =>
      ⟨a.2, (arithmetic_action_block_formula _ _).trans (I.sub_one_annihilates_and_commutes_ad (v.1 m) e)⟩, k⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => germ_bound_of_dvd (a (germ_bound_of_dvd s mem_subfield_of_algebraic_sequence)) (triple_sub_one_mul_eq_zero _ (by omega)))
    fun a s => germ_bound_of_dvd (a (germ_bound_of_dvd s mem_subfield_of_algebraic_sequence)) (triple_sub_one_mul_eq_zero _ (by omega))
end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
