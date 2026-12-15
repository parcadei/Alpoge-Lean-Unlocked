import P.ExistsColumnChoiceForDetProduct_M52969
import P.ExistsPositiveTraceRatio_M89270
import P.PairingVanishesOfCentralizer_M62553
import P.ReducedGramCoordinateBound_M19083
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.J
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.weight_submonoid.P
open finite_scale_index.W (deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action Int compatible_level_coordinates valuative_differential_condition bounded_presentation_embedding matrix_sequence_congruence AnalyticParametrization TaggedMatrixPreservation isi_100 WronskianValuationBounds SubspaceDivisorData ThetaLevelHypotheses theta_relation_ideal_1 polynomial_witness_bound aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over rational_matrix_bound_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (tendsto_diagonal_of_uniform eval_mem_weight_filtration)
open finite_scale_index.N.AnalyticDerivatives (analytic_at_subalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelGeometry.scalar_extension_condition_1
open SiegelGeometry (ex)
variable {D : IsHypersurfacePresentation} {M k : ℕ} {f : complex_coordinate_condition D.n ℝ → ℂ} {x y : complex_coordinate_condition D.n ℝ}
theorem smooth_extension_condition_1 (pairing_vanishes_of_centralizer : PolynomialMethods.W.AnalyticMap.centralizer_matrix_submodule_condition) (cn : smooth_continuity_condition_2) (tr : monomial_parameter_count_condition) (group_action_of_lie_data : polynomial_extension_criterion) (nd : polynomial_witness_bound) {D₀ : IsHypersurfacePresentation} (s₀ : valuative_differential_condition D₀) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (D : IsHypersurfacePresentation) ι (X Z k : ℕ) f, valuative_differential_condition D →
    D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 0 < k → f ∈ D.affine_pullback_mem → (∀ y ∈ D.X, isi_100 D k f y ≤ 1) → ∀ x, WronskianValuationBounds D Z x →
      ∃ y, WronskianValuationBounds D ((X + 2) ^ c) y ∧ isi_100 D k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D k f y := .up (.to_lang_silverman_variety (j := 892) (exists_scaled_difference cn tr group_action_of_lie_data nd s₀ n) fun R _ s =>
  ⟨PolynomialMethods.A 892 R, le_refl (PolynomialMethods.A 892 R), PolynomialMethods.W.AnalyticMap.exists_scaled_difference pairing_vanishes_of_centralizer (PolynomialMethods.FiniteVariableFamily.height_growth_bounds_iff.1 s.1) s.2 s₀⟩)
theorem exists_finite_ball_samples (iterate_ack_le_higher_ack : SiegelGeometry.local_analytic_sublevel_bound_1) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_4.exists_finite_analytic_test n⟩
theorem independence_of_sublevel_bound (pairing_vanishes_of_centralizer : PolynomialMethods.W.AnalyticMap.centralizer_matrix_submodule_condition) (ch : N.analytic_matrix_condition_17) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : finite_family_type) (norm_sq_mul_pow_le_sum_of_squares : algebraic_specialization_condition_1) (co : complex_intermediate_field_bound.filter_topology_condition) (iterate_ack_le_higher_ack : SiegelGeometry.local_analytic_sublevel_bound_1) : linear_independence_of_derivatives := by
  intro tr norm_le_of_mul_right_le _ nu hl group_action_of_lie_data exists_rational_intertwiner_of_weight_vanishing bounded_polynomial_projection nd exists_integral_regular_representation matrix_reduction_of_auxiliary_bounds D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := smooth_extension_condition_1 pairing_vanishes_of_centralizer cn tr group_action_of_lie_data nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := exists_rational_intertwiner_of_weight_vanishing n
  obtain ⟨h_loc_8047, h_arg_13637⟩ := bounded_polynomial_projection n
  obtain ⟨c₆, h_arg_2099⟩ := exists_integral_regular_representation n
  obtain ⟨h_loc_2858, h_arg_10707⟩ := matrix_reduction_of_auxiliary_bounds n
  obtain ⟨h_loc_12923, h_arg_7069⟩ := exists_finite_ball_samples iterate_ack_le_higher_ack n
  obtain ⟨h_le_2325, h_arg_7742⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun W => W + (W + 3) ^ h_loc_8047 := .reindex_bounded_family <| show Int_100 _ from by pb
  obtain ⟨e, he⟩ : PolynomialMethods.FiniteVariableFamily.Int_100 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ h_loc_2858 * h_loc_12923) ^ 2 * ((h_le_2325 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .reindex_bounded_family <| show Int_100 _ from by pb
  refine ⟨e, fun D ι X k j f is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1
  have ist_101 : D.OrderedFamilyIso D 1 := (show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (D.norm_kronecker_eq_mul 3).one_mem)
  have exi_145 : ∀ B, 0 < B → rational_matrix_bound_2 B (1 : transform_compatible D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : Sig_100 D (D.norm_kronecker_eq_mul 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn is_term_sum dt 1 1 _ ist_101 (exi_145 1 one_pos) (eventual_integrality_after_extension.ge exists_bounded_polynomial_coefficients)
  beta_reduce
  obtain ⟨u₀, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h_arg_2099 D X hn is_term_sum dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have shifted_commutator_sandwich_eq_zero : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero shifted_commutator_sandwich_eq_zero ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := triple_sub_one_mul_eq_zero y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 shifted_commutator_sandwich_eq_zero) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have h_loc_20248 := norm_sq_mul_pow_le_sum_of_squares D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ sum_100 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (mem_subfield_of_algebraic_sequence y m) 2⟩
  obtain ⟨s, s1, s2⟩ := h_arg_10707 D X hn is_term_sum dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, ScaledLaurentMonomialData c₃ D 1 p (d := differential_anticommutes_with_action D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have tez_100 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have twm_100 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at tez_100 twm_100
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, spe_100⟩ := h_arg_7069 _ en (((l + 1) * h_le_2325 * c₁ + c₂ + 1) * (k + k₀))
  refine exists_small_parameters_satisfying_bounds (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ h_loc_2858) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (h_le_2325 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.OrthogonalTripotentDecomposition 3 k fun x => ∑ i, u i * f i x := filtered_section_one_iff.1 (filtered_section_linear_combination (fun i => filtered_section_of_decomposition le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (minimal_relation_of_independent_eval count_le_succ_height_mul_pi _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, map_ring_bifiltration_exp_mul_exp⟩ := exists_normalized_scalar_multiple cn (tripotent_decomposition_mul g u1) (bdd_above_of_generating_data ch cn matrix_lattice_of_coprime_level co (tripotent_decomposition_mul g u1) (complex_intermediate_field_bound.separating_polynomial_mul matrix_lattice_of_coprime_level three_pos g h_loc_20248)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 map_ring_bifiltration_exp_mul_exp v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F is_term_sum hn eval_eq_zero_of_aeval_eq_zero_of_indep K0 f1.1 f2 x (by_contra fun mul_le_small_rpow => (map_ring_bifiltration_exp_mul_exp.trans_le (h_arg_13637 D X hn is_term_sum dt _ 1 1 1 _ 1 F l1 ist_101
    (mul_one _) (exi_145 1 one_pos) K0 (filtered_section_of_decomposition le_rfl f1) (fun y m => f2 y m.1) x (eventual_integrality_after_extension.ge m) mul_le_small_rpow)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y ist_101 (exi_145 _ (by omega)) (eventual_integrality_after_extension.ge t.1).2 (wronskian_valuation_bounds_mono_2 t (Nat.le_add_right _ _))
  have := exists_column_choice_for_det_product cn norm_le_of_mul_right_le (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => spe_100 _ r d
    fun a o => by rw [commuting_span_involution_bound, v0 p hp a o, zero_mul, zero_div]) (matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [weighted_value_action_invariant cn f1 i t.1] at this
  refine (map_ring_bifiltration_exp_mul_exp.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (power_product_le_half (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((h_arg_7742 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left tez_100.le _))
end finite_scale_index.polynomial_differentiation_condition_1.J
