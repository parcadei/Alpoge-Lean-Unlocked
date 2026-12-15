import P.DyadicDegreeBounds_M43725
import P.NumberFieldHeightEstimate_M70911
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField
open differentiable_function_integral_estimate (Ari_100 rep_top_eq_smul EncodingSizeBounds uniform_matrix_bound_1 ConjugateIntegralOrder FiniteMatrixPresentation EquivariantFiltrationFamily number_field_height_of_polynomial_height)
open differentiable_function_integral_estimate.P (transfer_derivation_bounds ideal_tuple_condition finite_feature_condition conjugate_integral_order_spec conjugate_order_of_bounded_features finite_feature_double coordinate_derivative_of_simple_root filtration_family_bound closed_embedding_of_bounds_le projective_ratio_map)
open PolynomialMatrix_4 (E ContainsSpecialLinear_1 Le con_101 valuation_comparison_of_relations le_expansion up exp_iterate_add)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def algebraic_coordinate_data_card_bound : Prop := uniform_matrix_bound_1 6 fun g r M 𝔲 D R => ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∃ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p, NormalizedWeightCoordinates M 𝔲 T ∧
  ∀ (k : Equ_100) [NumberField k], galois_equivariant_correspondence_growth.dou_100 M ∈ k → (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (definable_coordinate_bounds (is_admissible_matrix.co M T) i)) ∧ (RationalAndLocalMatrixData k (definable_coordinate_bounds (is_admissible_matrix.co M T))).ncard ≤ E 9 R
def lie_closed_subspace_expression_bound : Prop := ∀ g r (𝔲 : Sub r) R, finite_index_span_condition 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, rational_block_condition A) → PolynomialExpressionBound 𝔩 N →
  PolynomialExpressionBound (bounded_doubled_coordinates g 𝔲 ⊔ 𝔩) (N + R)

lemma encoding_size_mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (h : EncodingSizeBounds D R) (l : R ≤ R') : EncodingSizeBounds D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma iterated_growth_bounds {R c : ℕ} (h_loc_15100 : ContainsSpecialLinear_1 R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [exp_iterate_add, Nat.reduceAdd]
  exact ⟨con_101 h_loc_15100 (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.measure_singleton_eq_zero h) Le.exists_exponential_counting_parameters)), up le_rfl,
    up (con_101 h_loc_15100 (Le.add (Le.measure_singleton_eq_zero le_rfl) (Le.measure_singleton_eq_zero (le_expansion _ _)))), up le_rfl⟩
lemma quadratic_growth_bounds {U c M μ n B : ℕ} (h_loc_2271 : ContainsSpecialLinear_1 U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_, valuation_comparison_of_relations h_loc_2271 ?_⟩ <;>
  repeat' first | exact Le.measure_singleton_eq_zero (by assumption) | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] PolynomialMatrix_4.E in
theorem number_field_polynomial_growth_bound (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (gc : conjugate_lift_and_filtered_expansion) (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (go : arithmetic_level_condition 8) (al : indexed_infinite_place_condition 8) (h_arg_13969 : theta_locus_of_escaping_curve 8)
    (li : algebraic_coordinate_data_card_bound) (submodule_condition_of_graded_generators : lie_closed_subspace_expression_bound) : number_field_height_of_polynomial_height := by
  classical
  intro finite_set_condition_of_polynomial hb inv_product_pos_and_le_inv_mul_pow g M lv r 𝔲 D R exists_common_period_mod_ideal μ hμ 𝒢 pr a d H t p hp A1 A2 off_diagonal_entry_eq_zero
  have M0 := lv.1
  have base_le_threshold : Ari_100 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have conjugate_orbit_condition : M ≤ R := (le_expansion 95 M).trans exists_common_period_mod_ideal.1.1
  have h_loc_15100 : ContainsSpecialLinear_1 R := lv.indexed_integral_expression.mono conjugate_orbit_condition
  have A := SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem G.f.siegel_algebra_condition
  have hu : OrthogonalMatrixSplitting 𝔲 := D.symm
  have cut := filtration_family_bound (theta_coordinate_value_pow_four_transform g r) D.θ pr (le_expansion 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) := cut.ofl_100 (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (galois_equivariant_correspondence_growth.dou_100 M) a
  have h_loc_159 : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [double_pair_locus_pow_four M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ q q' → q ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a →
      ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) q → q' ∈ EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le q') = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le q) ∧
        ¬ D.theta_locus_at (EquivariantFiltrationFamily (theta_coordinate_value_pow_four_transform g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (h_loc_159 σ s)).2 q q' c
    obtain ⟨tensor_valuation_bound, coordinate_ratio_bound⟩ := (deriv_eq_sub_base_value ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((filtration_family_bound _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).ofl_100 subset_rfl)
    exact ⟨tensor_valuation_bound.1 m, derivation_coordinate_eq_sum, fun k => n (coordinate_ratio_bound k)⟩
  obtain ⟨c, block_matrix_complexity_bound, inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow g M lv r R exists_common_period_mod_ideal.1
  obtain ⟨pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := iterated_growth_bounds h_loc_15100 block_matrix_complexity_bound
  have finite_set_condition_of_polynomial := finite_set_condition_of_polynomial g M base_le_threshold r 𝔲 D _ (encoding_size_mono exists_common_period_mod_ideal (le_expansion 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) pair_eq_code_of_equality cut
  have hb := hb g M base_le_threshold r 𝔲 D _ (encoding_size_mono exists_common_period_mod_ideal (le_expansion 131 R)) μ (hμ.trans (le_expansion 131 R)) 𝒢
    fun F h => ⟨closed_embedding_of_bounds_le (pr F h).1 (le_expansion 131 R) (le_expansion 131 R), (pr F h).2⟩
  have pm : p ∈ theta_coordinate_value_pow_four_transform g r := hp.1
  obtain ⟨T, CompatibleLevelOperators, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R exists_common_period_mod_ideal p pm
  have number_field_pair_height : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have ModularLinearAlgebra := (le_expansion 130 R).trans f1
  have h_loc_11205 := block_matrix_complexity_bound.trans f1
  clear pair_eq_code_of_equality f1 block_matrix_complexity_bound cut
  generalize E 30 (E 131 R) = U at *
  have h_loc_2271 := h_loc_15100.mono ModularLinearAlgebra
  obtain ⟨q0, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := quadratic_growth_bounds h_loc_2271 h_loc_11205 (conjugate_orbit_condition.trans ModularLinearAlgebra) (hμ.trans ModularLinearAlgebra) (exists_common_period_mod_ideal.2.1.trans ModularLinearAlgebra) rfl
  have valuation_bound_apply_pair := ModularLinearAlgebra.trans (le_expansion 1 U)
  have bQ := h_loc_2271.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, differential_field_condition_11, hB, q0, definable_exists_finite_coefficient_data⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast definable_exists_finite_coefficient_data⟩
  have h_loc_9464 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have h_loc_15412 := inv_product_pos_and_le_inv_mul_pow _ (h_loc_9464 0).2 Q valuation_bound_apply_pair q0
  refine or_iff_not_imp_right.2 fun h_arg_3936 => ?_
  have hT := CompatibleLevelOperators.1
  have matrix_tuple_value : HomogeneousEliminationData (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (mem_orbit_closure_of_mem _ CompatibleLevelOperators)
  obtain ⟨valuation_extension_of_weighted_sequences, -, complex_coordinate_transform_1⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, matrix_tuple_value⟩ hp off_diagonal_entry_eq_zero
  obtain ⟨dg, -, -⟩ := conjugate_integral_order_spec h0 A2
  obtain ⟨-, Ha, H0⟩ := conjugate_integral_order_spec h0 A1
  rw [← coordinate_estimate_eq matrix_tuple_value] at dg ⊢
  have sum_mul_vec_smul := coordinate_derivative_of_simple_root h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = galois_equivariant_correspondence_growth.dou_100 M by rw [galois_equivariant_correspondence_growth.dou_100]; push_cast; rfl] at sum_mul_vec_smul
  have h_le_4049 : ∀ o, transfer_derivation_bounds (a' o) ≤ H := by
    rintro (_ | i)
    exacts [sum_mul_vec_smul.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (definable_coordinate_bounds (D.θ T))
  let η := definable_coordinate_bounds (is_admissible_matrix.co M T)
  have nb : NumberField (⊥ : Equ_100) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, scaled_product_le⟩ : ∃ (k : Equ_100) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := sum_mul_vec_smul.1.elim dg
    have h_loc_24935 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, number_field_sup_adjoin_range ⊥ fun i => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k₀ (h_loc_24935 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_loc_24935)))).trans (d0.trans (Nat.mul_le_mul_right d bracket_quadratic_form_le))⟩
  have exists_level_fixing_number_field : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → preserves_tagged_data O σ → ∀ a ∈ (⊥ : Equ_100), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjugate_entry_mem ⊥ ξ i
  have rational_box_approximation_of_definable_1 : galois_equivariant_correspondence_growth.dou_100 M ∈ k := mk (.inl none)
  obtain ⟨h_loc_23158, eta_nat_add⟩ := hn k rational_box_approximation_of_definable_1 fun i => mk (.inr i)
  replace eta_nat_add := eta_nat_add.trans number_field_pair_height
  obtain ⟨k₁, _, h_arg_14589, h_mem_878, h_arg_1429⟩ : ∃ (k₁ : Equ_100) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, number_field_sup_adjoin_range k h_loc_23158, le_sup_left, adjugate_entry_mem k η, valuation_comparison_iff A k h_loc_23158 eta_nat_add⟩
  obtain ⟨y, homogeneous_system_of_integral_extension⟩ : ∃ y, TorusCoordinateRealization M T k₁ y := ⟨fun i => ⟨η i, h_mem_878 i⟩, hT, h_arg_14589 rational_box_approximation_of_definable_1, fun _ => rfl⟩
  have h_loc_6610 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T' → ¬ bounded_period_condition 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ exists_alg_equiv_of_fixed_values ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := analytic_sequence_of_orthogonal_splitting l hu n1 power_growth_estimate_of_le_pow
    refine h_arg_3936 ⟨σ, T', _, fun i => hσ (some i), h_loc_159 σ hσ, ⟨pm, exists_alg_equiv_of_fixed_values.2.1, homogeneous_of_coordinate_eq (fun z => D.eval_ne_zero_iff_eventually pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, mul_vec_eq_zero_of_det_ne_zero polynomial_bound_by_sixth_power, homogeneous_bound_prod_pow (submodule_condition_of_graded_generators g r 𝔲 R exists_common_period_mod_ideal.2.2.2 𝔫 _ n1.2.1 eight_mul_sq_le_add_three_cube) f2⟩
    rw [coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values), coordinate_estimate_eq matrix_tuple_value]; ext i; simp [definable_coordinate_bounds]
  obtain ⟨h_loc_21711, h_arg_6406⟩ := finite_and_ncard_le_finrank ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have h_le_8259 : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (h_loc_21711.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_loc_21711.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset h_loc_21711).trans h_arg_6406
  let I := Nat.log 2 δ + 1
  have sublattice_degree_inequalities : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have two_mul_I_ne_zero : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := exists_level_assignment 𝒮 (fun i coordinate_values => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) σ T T') ∧ Sum.elim a' (definable_coordinate_bounds (D.θ T')) = coordinate_values ∧ bounded_lift_relation 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine lie_102 D hT (h_loc_9464 i).1 (fun s hs k N S a b c d => finite_set_condition_of_polynomial s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, exists_alg_equiv_of_fixed_values⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values) valuation_extension_of_weighted_sequences complex_coordinate_transform_1
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (sublattice_degree_inequalities.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_loc_23187 := ht_nonneg_of_number_field y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have pol_105 : 0 ≤ Y := by rw [hY]; positivity
  have ArithmeticMatrixTheory : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(h_loc_9464 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨height_one_prime_weight, hl⟩ : ∃ height_one_prime_weight, height_one_prime_weight = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := PowerSeriesFrobeniusLift.number_field_height_estimate_2 G.f.siegel_algebra_condition ⊥ 1 one_pos exists_level_fixing_number_field _ ξ k 𝒮 (fun t => height_one_prime_weight + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun coordinate_values h' k' _ transfer_of_algebraic_independent_images h_mem_1746 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hj fun a => σ₀ (ξ a)
      show DifferentialHeightData k' _ (height_one_prime_weight + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at derivation_coordinate_eq_sum deriv_eq_sub_base_value ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (height_bound_for_tagged_conjugates wt h0 k' (transfer_of_algebraic_independent_images (mk (.inl o))) (h_mem_1746 (.inl o)) ho (h_le_4049 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (adjoin_range_compositum_bound A wt ⊥ k k' hk one_pos exists_level_fixing_number_field h_loc_23158 eta_nat_add s0 transfer_of_algebraic_independent_images h_mem_1746 (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ exi_119 dot_product_singleton_words ad_cube_apply_eq_ad_apply => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, exists_alg_equiv_of_fixed_values⟩ := gc g r M M0 hg.exists_independent_descent _ (h_loc_159 _ s1) T hT
      have e' : Sum.elim a' (definable_coordinate_bounds (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (coordinate_estimates_map (filtered_matrix_expansion_transfer D exists_alg_equiv_of_fixed_values)) i).trans (s2 (.inr i))])
      have e'' : definable_coordinate_bounds (is_admissible_matrix.co M T') = fun a => σ (η a) := coordinate_estimates_map exists_alg_equiv_of_fixed_values
      have p1 : TorusCoordinateRealization M T k₃ fun a => ⟨η a, dot_product_singleton_words a⟩ := ⟨hT, exi_119 rational_box_approximation_of_definable_1, fun _ => rfl⟩
      have p2 : TorusCoordinateRealization M T' k₃ fun a => ⟨_, ad_cube_apply_eq_ad_apply a⟩ := ⟨exists_alg_equiv_of_fixed_values.2.1, exi_119 rational_box_approximation_of_definable_1, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, dot_product_singleton_words a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (height_eq_of_complex_coordinates_eq h0 fun i => (homogeneous_system_of_integral_extension.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, dot_product_singleton_words a⟩) = ht y)]
        exact add_le_add le_rfl (ArithmeticMatrixTheory i derivation_coordinate_eq_sum)
      rw [← e'']
      rcases deriv_eq_sub_base_value with rfl | quadratic_forms_eq_sum_embeddings
      · exact ((h_loc_15412 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_loc_6610 _ _ s1 exists_alg_equiv_of_fixed_values)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (coordinate_estimate_eq ((D.sep T hT T' exists_alg_equiv_of_fixed_values.2.1).2 o))))⟩) le
      · exact ((inv_product_pos_and_le_inv_mul_pow _ (h_loc_9464 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => quadratic_forms_eq_sum_embeddings ⟨T', ⟨_, s1, exists_alg_equiv_of_fixed_values⟩, e', x⟩).mono
          (fun O x => x) le
  have constantZero_1 : 0 < B := by linarith
  have e2 : DifferentialHeightData k (Gal_100 M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U h_arg_14589).2 h_arg_1429
    (((h_loc_15412 𝔲 T T k₁ y y hu homogeneous_system_of_integral_extension homogeneous_system_of_integral_extension).2.resolve_right (h_loc_6610 (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_loc_23187 constantZero_1 (by rw [pow_zero, mul_one]; nlinarith)) (ArithmeticMatrixTheory 0 (Nat.zero_le _))))
  have spe_100 := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T valuation_extension_of_weighted_sequences y _ rational_box_approximation_of_definable_1 (fun i => mk (.inr i)) homogeneous_system_of_integral_extension nm (fun Φ a1 a2 a3 le_one_sub_inv_mul => by
    by_contra! x
    have := h_arg_13969 g M lv r 𝔲 D _ Φ hV' a1 a3 le_one_sub_inv_mul (by rwa [a2])
    exact complex_coordinate_transform_1 (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (height_eq_of_complex_coordinates_eq h0 fun i => (b i).symm).trans_le c
  have mul_mem_both : 0 ≤ field_height_constant k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 spe_100
  have h_loc_24620 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 h_le_8259
  have integral_polynomial_hypothesis_of_aux_conditions := exists_exponential_counting_parameters (L := field_height_constant k + H) (continuous_dbar_norm_sq_sum := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (height_one_prime_weight := height_one_prime_weight) h_loc_23187
    (add_nonneg mul_mem_both H0) (Nat.cast_nonneg U) constantZero_1 h_loc_24620 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ h_loc_24620)))
    (spe_100.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at integral_polynomial_hypothesis_of_aux_conditions
  have eval_zero_combination_eq_sq := dyadic_degree_bounds H0 (by positivity) definable_exists_finite_coefficient_data (hδ ▸ scaled_product_le) definable_formula_exists_arrays integral_polynomial_hypothesis_of_aux_conditions
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have commutator_eq_pairing_smul : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at log_product_ratio_le_matrix_bound commutator_eq_pairing_smul eval_zero_combination_eq_sq ⊢
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h_loc_18786 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) has_maximal_galois_displacement).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le has_maximal_galois_displacement (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, dot_product_singleton_words⟩ := matrix_image_feature_bounds h0 D.α (x := F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => h_mem_878 (i, _)⟩
    (fun i => ((conjugate_integral_order_spec h0 ⟨k₁, inferInstance, y, le_rfl, homogeneous_system_of_integral_extension.2.2, eval_zero_combination_eq_sq⟩).2.1 (i, _) :)) (by linarith)
    fun i => (exists_common_period_mod_ideal.2.2.1 i).trans valuation_bound_apply_pair
  have ad_cube_apply_eq_ad_apply := finite_feature_double h0 m1 dot_product_singleton_words
  rw [matrix_image_coordinates_eq D (projective_ratio_map n0)] at ad_cube_apply_eq_ad_apply
  obtain ⟨k₂, n₂, z, evr_100, blm_100, def_100⟩ := conjugate_order_of_bounded_features h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), ad_cube_apply_eq_ad_apply i]) (by positivity) (by simpa using eva_104)
  exact ⟨k₂, n₂, z, evr_100, blm_100, def_100.trans ((differentiable_function_integral_estimate.P.exists_exponential_counting_parameters bQ log_product_ratio_le_matrix_bound (by linarith)).trans (pow_le_pow_right₀ (by linarith) map_ring_bifiltration_exp_mul_exp))⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth
