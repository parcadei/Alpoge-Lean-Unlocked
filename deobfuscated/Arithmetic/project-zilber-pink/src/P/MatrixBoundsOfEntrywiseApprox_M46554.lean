import P.LieComparisonOfRootRelations_M32831
import P.AnalyticCoordinateData_M41451
import P.ValuationOfLieReduction_M18732
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem adjoint_relation_of_comparison (l1 : coefficientNorm_1) (exi_119 : SiegelGeometry.period_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (height_succ_le_pow_two : mv_polynomial_continuity_condition) (base_le_threshold : PadicLieComparison) (h_loc_10482 : continuous_polynomial_bound) (polynomial_continuity_2 : polynomial_continuity_condition_17) : adjoint_relation_of_local_coordinates := by
  intro g 𝔫
  by_cases h : ∃ τ, SiegelGeometry.lie_subspace_compatible 𝔫 τ
  swap
  · exact ⟨0, 𝔫.zero_mem, fun τ hτ => absurd ⟨τ, hτ⟩ h⟩
  obtain ⟨τ₀, h⟩ := h
  obtain ⟨N, hN, h1⟩ := (count_le_succ_height_mul_pi g 𝔫 τ₀ h).2.2.1
  obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
  refine ⟨_, h2, fun τ hτ => ?_⟩
  obtain ⟨τ', h4, h5⟩ := SiegelGeometry.finite_place_chordal_distance_properties.T.affine_height_le_of_pullback_vanishes l1 exi_119 count_le_succ_height_mul_pi height_succ_le_pow_two base_le_threshold h_loc_10482 polynomial_continuity_2 g 𝔫 τ N t hτ hN h2 h3
  exact ⟨τ', h4, h5.2 _ h2 rfl, h5.2⟩

theorem matrix_condition_pow_zero : rational_matrix_size_bound 1 (J (Fin g) ℚ) := ⟨_, abs_symplectic_entry_le_one_1, map_symplectic_matrix_2 ℚ⟩
theorem bilinear_operation_height_bound {X Y : ℕ} {x y : is_projective_tensor_power g r ℚ} (h : rational_matrix_size_bound X x) (h' : rational_matrix_size_bound Y y) :
    rational_matrix_size_bound (2 * (Fintype.card (power_series_order_ideal g) ^ 2 * (X * Y))) (bilinear_operation_bound x y) :=
  (((h'.trdeg_of_independent_coordinate_polynomials.mul matrix_condition_pow_zero).mul h).fg_adjoin_and_is_transcendence_basis ((h.trdeg_of_independent_coordinate_polynomials.mul matrix_condition_pow_zero).mul h')).mono (le_of_eq (by ring))
theorem block_matrix_height_bound {X k : ℕ} {a : upper_half_plane_relation g ℚ} {v : is_projective_tensor_power g r ℚ} {S : IteratedIdealBounds r ℚ} (hk : k ≤ X) (ha : rational_matrix_size_bound X a) (wed_100 : rational_matrix_size_bound X v)
    (hS : rational_matrix_size_bound X S) : rational_matrix_size_bound (X + Fintype.card (power_series_order_ideal g) * (X * 1)) (bounded_aeval_of_common_denominator (k : ℚ) a v S) := bounded_matrix_iff.2 fun i j => by
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  have le := Nat.le_add_right X (Fintype.card (power_series_order_ideal g) * (X * 1))
  have h1 : rational_matrix_size_bound _ ((k : ℚ) • (1 : IteratedIdealBounds r ℚ)) := (rational_matrix_size_one.smul k).mono (((mul_one k).trans_le hk).trans le)
  have h0 : ∃ z : ℤ, |z| ≤ (X + Fintype.card (power_series_order_ideal g) * (X * 1) : ℕ) ∧ (z : ℚ) = 0 := ⟨0, Nat.cast_nonneg _, rfl⟩
  rw [bounded_aeval_of_common_denominator, specialize_block_matrix, neg_smul]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [bounded_matrix_iff.1 (ha.mono le) x y, h0, bounded_matrix_iff.1 (wed_100.mono le) x y,
    bounded_matrix_iff.1 ((wed_100.trdeg_of_independent_coordinate_polynomials.mul matrix_condition_pow_zero).exi_106.mono (Nat.le_add_left _ _)) x y, bounded_matrix_iff.1 h1.exi_106 x y, bounded_matrix_iff.1 (hS.mono le) x y,
    h0, h0, bounded_matrix_iff.1 h1 x y]

theorem rational_local_data_of_size_bounds (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (g r : ℕ) : ∃ f, Poly f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : is_projective_tensor_power g r ℚ)
    (W : IteratedIdealBounds r ℚ), IndicatorDecomposition 𝔥 B L → 0 < q → q ≤ X → rational_matrix_size_bound X V → rational_matrix_size_bound X W → W.IsSymm →
      RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → finite_index_span_condition 𝔥.toSubmodule X → finite_index_span_condition B X → finite_index_span_condition L X →
      finite_index_span_condition 𝔨.toSubmodule (f X) := by
  have n0 := Poly.const (Fintype.card (power_series_order_ideal g))
  have ite_101 := Poly.analytic_at_matrix_of.mul .analytic_at_matrix_of
  have ite_102 := (Poly.const 2).mul .analytic_at_matrix_of
  have fou_104 := fun {f} (h : Poly f) => (Poly.const 2).mul ((n0.pow 2).mul (Poly.analytic_at_matrix_of.mul h))
  have P := (((((ite_102.mul .analytic_at_matrix_of).mul .analytic_at_matrix_of).add (ite_102.mul (n0.mul ite_101))).add (ite_102.mul (fou_104 .analytic_at_matrix_of))).add (fou_104 (n0.mul ite_101))).add
    (ite_102.mul ite_102)
  refine ⟨_, P.add (n0.mul (P.mul (.const 1))), fun ε 𝔥 B L 𝔨 q X V W t q0 bracket_quadratic_form_le hV hW hs exists_alg_equiv_of_fixed_values s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := is_unit_det_of_group_condition (group_condition_of_symmetric dot_product_singleton_words (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have definable_formula_exists_arrays := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := q0.trans_le bracket_quadratic_form_le
  beta_reduce
  generalize int_109 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | rational_matrix_size_bound (Z + Fintype.card (power_series_order_ideal g) * (Z * 1)) A}
  let Φ := lie_expression_transform (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ assemble_block_linear_map ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, rational_matrix_size_bound X a → rational_matrix_size_bound X v → rational_matrix_size_bound X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v wed_100 S hS ia exists_uniform_adjoint_residual_bound is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((exists_alg_equiv_of_fixed_values _).1 ((hm _).2 ⟨k, hε, a, ha, v, wed_100, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = bounded_aeval_of_common_denominator ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • bilinear_operation_bound V v - bilinear_operation_bound V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (common_denominator_conjugate dot_product_singleton_words (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [smul_bounded_aeval _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, block_sum_eq_reindex_1, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have evr_100 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have blm_100 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have def_100 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have par_102 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have auxiliary_height_bound : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) par_102
    have is_integrally_closed_mv_polynomial_fin := rational_matrix_size_bound.mul (m := power_series_order_ideal g) ia hV
    rw [e]
    exact block_matrix_height_bound (by omega) ((ia.smul _).mono (by omega))
      (((((exists_uniform_adjoint_residual_bound.smul _).mono evr_100).fg_adjoin_and_is_transcendence_basis ((is_integrally_closed_mv_polynomial_fin.smul _).mono (def_100 _))).add ((hV.smul _).mono auxiliary_height_bound)).mono (by omega))
      ((((((is.smul _).mono evr_100).add (((bilinear_operation_height_bound hV exists_uniform_adjoint_residual_bound).smul _).mono (def_100 _))).fg_adjoin_and_is_transcendence_basis (bilinear_operation_height_bound hV is_integrally_closed_mv_polynomial_fin)).add
        ((hW.smul _).mono par_102)).mono (by omega))
  rw [← conjugation_inverse_cancel hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, wed_100, S, hS, e⟩ := (hm _).1 ((exists_alg_equiv_of_fixed_values _).2 hA)
  have com_109 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_condition_zero matrix_condition_zero matrix_condition_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => com_109 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_condition_zero matrix_condition_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => com_109 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_condition_zero ⟨Z, h1, rfl⟩ matrix_condition_zero) v wed_100)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => com_109 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_condition_zero matrix_condition_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this

theorem upper_half_plane_action_inv_cancel (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    upper_half_plane_action α (upper_half_plane_action α⁻¹ T) = T := by
  rw [← ((number_field_polynomial_data_2 g r T hT).2.2.2 _ (linear_independence_eq g r α h).1).2.2 α h, mul_nonsing_inv _ (is_unit_det_of_group_condition h), ((exists_square_decomposition_of_quartic _).2.2.1 T).1]
theorem curve_label_mem_normalizer (m1 : block_coordinate_linearity_and_recovery) {𝔥 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : Sub r} (t : IndicatorDecomposition 𝔥 B L) (ε : Bool) :
    quotient_curve_label g r ∈ (mk ε 𝔥 B L).normalizer := (LieSubalgebra.mem_normalizer_iff' _ _).2 fun A hA => by
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  obtain ⟨c, -, a, ha, v, wed_100, S, hS, rfl⟩ := (hm _).1 hA
  rw [quotient_curve_label, block_matrix_commutator _ _ _ _ _ _ m1 (t.1 a ha) zero_family_of_tendsto_at_top]
  refine (hm _).2 ⟨0, fun _ => rfl, 0, 𝔥.zero_mem, v, wed_100, _, L.smul_mem 2 hS, ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, pairing_eq_zero_of_orthogonal, one_smul, mul_one]

theorem exists_polynomial_period_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (g r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ f, Poly f ∧ ∀ (𝔩 : Lie (g + r)) T N, period_matrix_bound_3 c T → PolynomialExpressionBound 𝔩 N → lie_subspace_compatible 𝔩 T → (SmallRangeSequence 𝔩 T → finite_index_span_condition 𝔩.toSubmodule (f N)) ∧
      ∃ h_arg_6425 : Lie (g + r), finite_index_span_condition h_arg_6425.toSubmodule (f N) ∧ h_arg_6425 ≤ 𝔩 ∧ lie_subspace_compatible h_arg_6425 T ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T = analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧
        ∀ 𝔲, bounded_doubled_coordinates g 𝔲 ≤ 𝔩 → bounded_doubled_coordinates g 𝔲 ≤ h_arg_6425 := by
  obtain ⟨e, he⟩ := ms g r c hc
  obtain ⟨f, pf, hf⟩ := rational_local_data_of_size_bounds m1 dot_product_singleton_words g r
  refine ⟨_, pf.comp ⟨e, fun _ => le_rfl⟩, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, bracket_quadratic_form_le, hs, wed_100, hs', exists_alg_equiv_of_fixed_values, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have exists_coordinate_slice_degree_lt_three := group_condition_of_symmetric dot_product_singleton_words (one_mem _) ((q : ℚ)⁻¹ • rational_box_approximation_of_definable_1 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three
  obtain ⟨pq', valuation_extension_of_approximation, -, abv_100⟩ := linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three
  have n1 := (((linear_independence_eq g r _ pq').2.2.2 _ _ (rational_and_local_matrix_data_symm hu exists_alg_equiv_of_fixed_values)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := analytic_compatibility g r _ n1.1
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨power_growth_estimate_of_le_pow, tez_100, -⟩ := integral_base_of_positive_level n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 bracket_quadratic_form_le ⟨v, by exact_mod_cast wed_100, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_arg_6425, c2⟩ := exists_local_matrix_data_1 hu (mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨) (analytic_composition_bound 𝔨) (ana_101 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have twm_100 := ((a3 _ power_growth_estimate_of_le_pow.2.1 (curve_label_mem_normalizer m1 t1 false)).2.2.2 power_growth_estimate_of_le_pow).2.1
  rw [e0, e1, e2, ← tez_100] at twm_100
  have evr_100 := (abv_100 _ _ c2).2.2 _ n1.1
  have blm_100 := ((abv_100 _ _ exists_alg_equiv_of_fixed_values).2.2 _ n1.1).2.2.1
  rw [upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq exists_coordinate_slice_degree_lt_three hT.1] at evr_100 blm_100
  refine ⟨fun h => key true 𝔩 (matrix_submodule_bound_combined (hA h) ▸ exists_alg_equiv_of_fixed_values :), h_arg_6425, key false h_arg_6425 c2, (lie_inclusion_iff hu c2 exists_alg_equiv_of_fixed_values).1 t2, evr_100.1 power_growth_estimate_of_le_pow,
    by rw [← evr_100.2.2.1, twm_100, blm_100], fun 𝔲 h => (lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_iff_zero_block_mem m1).2 ((lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) exists_alg_equiv_of_fixed_values).2 h hA), rfl⟩

theorem differential_submodule_condition_1 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) : lie_membership_trace_criterion := by
  intro g r c hc
  obtain ⟨f, pf, hf⟩ := exists_polynomial_period_bound exists_square_decomposition_of_quartic m1 dot_product_singleton_words number_field_polynomial_data_2 linear_independence_eq analytic_compatibility ms g r hc
  obtain ⟨e, he⟩ := (local_estimate_polynomial (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))).comp pf
  refine ⟨e, fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_dual_coordinate_expansion ((hf 𝔥 T N hT hS (((core_condition_22 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (analytic_growth_bound_of_local_estimates (power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : upper_half_plane_relation (g + r) ℤ, toC (exists_derivation_over_algebraic_extension B) = rational_box_approximation_of_definable_1 ℂ B := map_rational_box ℂ
  have shifted_commutator_sandwich_eq_zero : Submodule.span ℂ (Set.range fun k => rational_box_approximation_of_definable_1 ℂ (h k)) ≤ exists_uniform_bound_of_small_sq_integral 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have mul_106 : ∀ Y, (∀ k, matrix_equiv_prod_fun ℂ (rational_box_approximation_of_definable_1 ℂ (l k)) ⬝ᵥ matrix_equiv_prod_fun ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => rational_box_approximation_of_definable_1 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => mul_106 Y ((h4 ℂ Y).1 hY)) shifted_commutator_sandwich_eq_zero, fun Y => ⟨fun hY k => (tensor_coordinate_dot_product _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => shifted_commutator_sandwich_eq_zero (mul_106 Y fun k => (tensor_coordinate_dot_product _ _).trans (hY k))⟩⟩

theorem finite_lie_subalgebras_of_bounded_index (G X : ℕ) : {𝔨 : Lie G | finite_index_span_condition 𝔨.toSubmodule X}.Finite := by
  have h1 : {A : upper_half_plane_relation G ℚ | rational_matrix_size_bound X A}.Finite := Set.Finite.image (rational_box_approximation_of_definable_1 ℚ) (s := {B : upper_half_plane_relation G ℤ | ∀ i j, |B i j| ≤ X})
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-X : ℤ) X).subset fun B h i j => abs_le.1 (h i j))
  refine Set.Finite.of_finite_image (f := fun 𝔨 => {A ∈ 𝔨.toSubmodule | rational_matrix_size_bound X A})
    (h1.finite_subsets.subset (Set.image_subset_iff.2 fun _ _ _ h => h.2)) fun 𝔨 h h_loc_10035 h' e => ?_
  exact LieSubalgebra.toSubmodule_injective (le_antisymm (le_trans h (Submodule.span_le.2 fun A hA => (e.le hA).1))
    (le_trans h' (Submodule.span_le.2 fun A hA => (e.ge hA).1)))

theorem mab_100 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (γ : GermExpressionBound g) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ δ : GermExpressionBound (g + r), laurent_series_compatible δ ∧ ∀ᶠ T' in 𝓝[theta_coordinate_value_pow_four_transform g r] T, ∀ c, Med_100 c (arithmeticAction_1 γ.1 (local_component_lifting T')) → period_matrix_bound_3 c (arithmeticAction_1 δ.1 T') := by
  obtain ⟨a1, a2, -, commuting_span_involution_bound, cs, -⟩ := ad_cube_apply_eq_ad_apply g r
  obtain ⟨b, hb⟩ : ∃ b : is_projective_tensor_power g r ℤ, ∀ i j, |(toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) i j), fun i j => by
      simpa [exists_positive_trace_ratio, sub_eq_add_neg] using abs_sub_round ((toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (dot_product_singleton_words g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((transpose_bilinear_operation (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((exists_square_decomposition_of_quartic g).2.1 γ).1
  have auxiliary_polynomial_substitution_1 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 ((dot_product_singleton_words g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (specialize_block_matrix ..).symm.trans
      ((congrFun (congrFun (congrArg (relation_term_family ℚ) e') i) j).trans (specialize_block_matrix ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (specialize_block_matrix ..).symm.trans
      ((congrFun (congrFun (congrArg (lower_block_projection_1 ℚ) e') i) j).trans (specialize_block_matrix ..))
    exact sub_left_injective h2 ▸ h1
  have ev : ∀ {m n : Type} [Finite m] [Finite n] (F : is_projective_tensor_power g r ℝ × WittCoordinateLift r → Matrix m n ℝ), Continuous F →
      (∀ i j, |F (elliptic_quotient_parameter T, is_semisimple_ad_of_commuting T) i j| ≤ 1 / 2) → ∀ᶠ T' in 𝓝[theta_coordinate_value_pow_four_transform g r] T, ∀ i j, |F (elliptic_quotient_parameter T', is_semisimple_ad_of_commuting T') i j| ≤ 1 :=
    fun F hF h => eventually_all.2 fun i => eventually_all.2 fun j =>
      (((hF.matrix_elem i j).abs.tendsto _).comp ((commuting_span_involution_bound T hT).prodMk (cs T hT))).eventually_le_const
        ((h i j).trans_lt (by norm_num))
  have c1 : Continuous fun p : is_projective_tensor_power g r ℝ × WittCoordinateLift r => toR (exists_derivation_over_algebraic_extension γ.1) * p.1 := continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : is_projective_tensor_power g r ℝ × WittCoordinateLift r => bilinear_operation_bound (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * p.1) :=
    ((c1.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub (continuous_const.matrix_mul c1)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev (fun p => toR (exists_derivation_over_algebraic_extension γ.1) * p.1 + exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (c1.add continuous_const) hb,
    ev (fun p => p.2.map re + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * p.1) + exists_positive_trace_ratio s)
      (((continuous_snd.matrix_map continuous_re).add (c2.const_smul (2 : ℝ)⁻¹)).add continuous_const) hs]
    with T' h1 h2 h3 c hc
  have h4 := (a2 (local_component_lifting T') h1.2 (elliptic_quotient_parameter T') (is_semisimple_ad_of_commuting T') (a1 T' h1).2.1).2.2.2.2 _ hγ (rational_box_approximation_of_definable_1 ℚ b) s auxiliary_polynomial_substitution_1
  rw [show field_range_le_of_ratios_generate _ _ _ = T' from (a1 T' h1).1, ← e, ← (exists_square_decomposition_of_quartic _).1, ← (exists_square_decomposition_of_quartic _).1] at h4
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, -⟩ := a2 _ hc.1 (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T' + exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) _ ((a1 T' h1).2.1.add (((auxiliary_polynomial_substitution_1.map Rat.cast).add
    ((transpose_bilinear_operation (exists_positive_trace_ratio (rational_box_approximation_of_definable_1 ℚ b)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T') m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨shifted_commutator_sandwich_eq_zero, mul_106.symm ▸ hc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm ▸ h2, fun i j => le_of_eq_of_le (congrArg abs ?_) (h3 i j)⟩
  exact (congrArg re (congrFun (congrFun scaled_product_le_scaled_sq i) j)).trans
    ((add_assoc (is_semisimple_ad_of_commuting T' i j).re (exists_positive_trace_ratio s i j) _).symm.trans (add_right_comm _ _ _))

theorem matrix_coordinate_polynomial_of_nondegenerate (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (inv_seven_mem_valuation_subring : LieComparisonWitness) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (algebra_identity_eq_1 : annihilator_analytic_extension_condition)
    (ms : differential_function_space) : matrix_coordinate_polynomial := by
  intro g r
  have exists_spanning_field_generators : ∀ {𝔥 : Lie (g + r)} {T}, SmallRangeSequence 𝔥 T → lie_subspace_compatible 𝔥 T ∧ analytic_sequence_of_auxiliary_hypotheses 𝔥 T = witt_coordinate_locus 𝔥 := fun h => ((core_condition_22 g r).2.2 _ h.1).2.2.1 _ h
  have h1 : ∀ 𝔩 : Lie (g + r), ∃ N, PolynomialExpressionBound 𝔩 N := fun 𝔩 => (exists_finite_index_span 𝔩.toSubmodule).imp fun N h => ⟨1, fun _ => one_mulVec _, by
    have : exists_derivation_over_algebraic_extension (1 : GermExpressionBound (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
    simp only [inv_one, this, Matrix.one_mul, Matrix.mul_one]
    exact h⟩
  refine ⟨h1, fun c N hc => ?_, fun Γ 𝔥 T hΓ hA T' hT' hc => ?_⟩
  · obtain ⟨f, -, hf⟩ := exists_polynomial_period_bound exists_square_decomposition_of_quartic m1 dot_product_singleton_words number_field_polynomial_data_2 linear_independence_eq analytic_compatibility ms g r hc
    exact ⟨_, finite_lie_subalgebras_of_bounded_index _ (f N), fun 𝔩 T hT hS => ⟨fun h => (hf 𝔩 T N hT hS (exists_spanning_field_generators h).1).1 h, fun h => (hf 𝔩 T N hT hS h).2⟩⟩
  obtain ⟨N, hN⟩ := h1 𝔥
  obtain ⟨O, K, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := (inv_seven_mem_valuation_subring g).2.2.2.2 (local_component_lifting T') hT'.2
  obtain ⟨c, G, c0, hG⟩ := (inv_seven_mem_valuation_subring g).2.2.2.1 K parameter_product_le_1 matrix_criterion_of_valuation_reduction
  obtain ⟨f, -, hf⟩ := exists_polynomial_period_bound exists_square_decomposition_of_quartic m1 dot_product_singleton_words number_field_polynomial_data_2 linear_independence_eq analytic_compatibility ms g r c0
  choose δ hδ prime_measure_eq_3 using fun γ => mab_100 exists_square_decomposition_of_quartic m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply γ hT'
  have tr : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ 𝔩, ∃ 𝔪, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 𝔪 ∧ (PolynomialExpressionBound 𝔩 N → PolynomialExpressionBound 𝔪 N) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      (SmallRangeSequence 𝔩 T → SmallRangeSequence 𝔪 (arithmeticAction_1 γ.1 T)) ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 T = analytic_sequence_of_auxiliary_hypotheses 𝔪 (arithmeticAction_1 γ.1 T) := fun γ h 𝔩 => by
    have exists_coordinate_slice_degree_lt_three := ((dot_product_singleton_words g r).2.2.1 γ h).1
    obtain ⟨𝔪, c⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three) 𝔩
    obtain ⟨evr_100, -, blm_100⟩ := (linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three).2.2.2 _ _ c
    rw [← funext ((exists_square_decomposition_of_quartic _).1 γ.1)] at blm_100
    exact ⟨𝔪, c, evr_100 γ rfl N, fun T hT => ⟨(blm_100 T hT).2.1, (blm_100 T hT).2.2.1⟩⟩
  have fin : (⋃ γ ∈ (G : Set (GermExpressionBound g)), ⋃ 𝔫 ∈ {𝔨 : Lie (g + r) | finite_index_span_condition 𝔨.toSubmodule (f N)},
      {𝔨 | RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (δ γ).1) 𝔨 𝔫}).Finite := G.finite_toSet.biUnion fun γ _ => (finite_lie_subalgebras_of_bounded_index _ _).biUnion fun 𝔫 _ =>
    Set.Subsingleton.finite fun 𝔨 h h_loc_10035 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm
  have arithmetic_matrix_domain_of_action := fin.inter_of_left {𝔨 | ∃ T₁, SmallRangeSequence 𝔨 T₁ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔨 T₁ ⊆ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)}
  have ev := eventually_nhdsWithin_iff.1 ((G.eventually_all.2 fun γ _ => prime_measure_eq_3 γ).and (mem_nhdsWithin_of_mem_nhds
    ((def_101.preimage (f := local_component_lifting) (continuous_id.matrix_submatrix _ _)).mem_nhds ist_100)))
  have key := mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hc).and_eventually ev).mono
    (q := fun X => X ∈ ⋃ 𝔨 ∈ _, witt_coordinate_locus 𝔨) (by
      rintro _ ⟨⟨γ, hγ, T₁, hT₁, rfl⟩, h⟩
      obtain ⟨𝔨, -, shifted_commutator_sandwich_eq_zero, mul_106⟩ := tr γ (hΓ γ hγ) 𝔥
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (mul_106 T₁ hT₁.1).1 ⟨hT₁.1, hA.2.1, sub_add_cancel (transfer_invariant_valuation_predicate T₁) (transfer_invariant_valuation_predicate T) ▸ (exists_uniform_bound_of_small_sq_integral 𝔥).add_mem hT₁.2 hA.2.2⟩
      obtain ⟨h2, h3⟩ := h ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1
      obtain ⟨γ₀, g1, g2⟩ := hG _ (cubic_threshold_le ⟨h3, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1.2⟩)
      obtain ⟨𝔫, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := tr _ (hδ γ₀) 𝔨
      have eight_mul_sq_le_add_three_cube := (polynomial_bound_by_sixth_power _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.1).1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      refine Set.mem_biUnion (s := _ ∩ {𝔨 | ∃ T₁, SmallRangeSequence 𝔨 T₁ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔨 T₁ ⊆ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)}) ⟨Set.mem_biUnion g1
        (Set.mem_biUnion (s := {𝔨 : Lie (g + r) | finite_index_span_condition 𝔨.toSubmodule (f N)})
          (t := fun 𝔫 => {𝔨 | RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (δ γ₀).1) 𝔨 𝔫}) ((hf 𝔫 _ N (h2 γ₀ g1 c g2) (power_growth_estimate_of_le_pow (shifted_commutator_sandwich_eq_zero hN)) (exists_spanning_field_generators eight_mul_sq_le_add_three_cube).1).1 eight_mul_sq_le_add_three_cube) n1),
        _, (mul_106 T hA.1).1 hA, ?_⟩ ((exists_spanning_field_generators ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2 ▸ (algebra_identity_eq_1 g r 𝔨 _ (exists_spanning_field_generators ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1).1)
      rw [← (mul_106 T hA.1).2]
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨γ, hγ, X, hX, rfl⟩))
  rw [arithmetic_matrix_domain_of_action.closure_biUnion, Set.mem_iUnion₂] at key
  obtain ⟨𝔨, ⟨-, T₁, shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := key
  exact mul_106 ((algebra_identity_eq_1 g r 𝔨 T₁ (exists_spanning_field_generators shifted_commutator_sandwich_eq_zero).1).2.2.1 T' hT' ((exists_spanning_field_generators shifted_commutator_sandwich_eq_zero).2.symm ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection))

end is_admissible_matrix.period_coordinate_list
