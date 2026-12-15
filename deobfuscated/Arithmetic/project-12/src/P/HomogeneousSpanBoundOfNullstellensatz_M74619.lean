module

public import P.FiniteScaleParameters_M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ModularMeasure_3
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : FiniteScaleParameters s n C₀ p)

omit [NeZero p] in
theorem equivariant_order_comparison {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (characteristic_locus → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : characteristic_locus → Γ} {Q : characteristic_locus → Δ} (hu : siegel_uniformization_1 (exi_114 E Q)) (hL : siegel_uniformization_1 L) (hi : Indep (exi_114 E Q) L) :
    filtration_level_condition_bounded_filtration_map L (y (fun ω => E ω - L ω) ⊞₂ l • witt_lift_matrix_condition W (exi_114 E Q)) = bounded_multiplier_of_cell_bounds W l y L := by
  obtain ⟨successor_subspace, generated_coordinate_element, h_arg_1672⟩ := uniform_pair_iff.1 hu
  have polynomial_size_bound_of_real_parameter : Indep Q (exi_114 E L) := (indep_pair_rotate hi.symm h_arg_1672).mono (random_variable_relation_refl _) (by analytic_polynomial_condition_holds_2)
  obtain ⟨uD, finite_configuration_data⟩ := uniform_independent_sub_observable successor_subspace (indep_of_observable_left hi (observable_relation_prime_power_zero_one _ _)) (random_variable_relation_refl L)
  have exists_map_of_commuting_action : bou_100 (exi_114 E L) (y fun ω => E ω - L ω) := (hy.exists_base_coordinates_of_galois_stable_line uD).mono (by analytic_polynomial_condition_holds_2)
  have even_coordinate_form : bou_100 (exi_114 E L) (l • witt_lift_matrix_condition W E) := bounded_smul_of_uniform valuation_assignment_equivariant successor_subspace (observable_relation_prime_power_zero_one _ _) l
  have h_loc_20795 := (mem_polar_cone_of_local (W := W) generated_coordinate_element.1).smul l
  have jet_eval : bou_100 Q (l • witt_lift_matrix_condition W Q) := bounded_and_zero_smul (bounded_parameter_set_of_loc generated_coordinate_element.1) l
  rw [(independent_sum_and_orthogonality h_arg_1672).1, smul_metric_cone_box, binary_sum_comm (l • witt_lift_matrix_condition W E), ← independent_parameter_bound polynomial_size_bound_of_real_parameter h_loc_20795 jet_eval exists_map_of_commuting_action even_coordinate_form,
    filtration_add_independent polynomial_size_bound_of_real_parameter (coordinate_pair_relation _ _) h_loc_20795 jet_eval (exists_uniform_witt_bound_1 exists_map_of_commuting_action even_coordinate_form), equivariant_transport_eq hy l (uniformization_of_pair_transform hL uD finite_configuration_data.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem residual_additivity_exception {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : characteristic_locus → ZMod q} {E : characteristic_locus → ZMod m}
    {Q : characteristic_locus → Fin (q / m)} (hX : Loc X) (hu : Loc (exi_114 E Q))
    (hpr : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (exi_114 E Q)) ≤ 2 * exists_integral_lift_of_integer s := by
  have back : observable_relation (exi_114 E Q) fun ω => exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have odd_box_size_mul_square : E ω = E ω' := by simpa [integer_lift_mod] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [exists_uniform_adjoint_residual_bound, odd_box_size_mul_square, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext odd_box_size_mul_square (Fin.ext e)
  have bounded_polynomial_family_univ : observable_relation (fun ω => exists_uniform_adjoint_residual_bound E ω + m * (Q ω : ℕ)) (exi_114 E Q) := by analytic_polynomial_condition_holds_2
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : characteristic_locus → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [valuation_matrix_eq_of_same_fibers (observable_residual_right X) (by analytic_polynomial_condition_holds_2 : observable_relation (exists_uniform_adjoint_residual_bound X) X), valuation_matrix_eq_of_same_fibers back bounded_polynomial_family_univ]
  refine rare_error_frame_bound h.two_le_index (hX.smooth_curve_pair_function (by analytic_polynomial_condition_holds_2)) (hu.smooth_curve_pair_function bounded_polynomial_family_univ) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (exi_114 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem exists_auxiliary_scale {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h_loc_3991 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h_loc_17569 : ρ ≤ s.lam)
    {X' : characteristic_locus → ZMod q} {V : characteristic_locus → ℤ} (hX : siegel_uniformization_1 X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (parabolic_lie_automorphism_iff_real : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : characteristic_locus → ZMod (p ^ n)} (h_arg_12311 : siegel_uniformization_1 X₀)
    (h_arg_18 : thi_100 (fun ω => X₀ ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_arg_13921 : siegel_uniformization_1 L₀)
    (h_arg_1167 : thi_100 (fun ω => L₀ ω ≠ derivation_residue_set _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound X') ∧ ∀ E, prime_power_residue_family_condition s E V →
      dist (filtration_level_condition_bounded_filtration_map V (ρ • T.q j E₀ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X' V))) (s.height_one_prime_weight • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨det_102, determinant_product_equations_of_pos⟩ := h.equivariant_prime_family_bound 4
  obtain ⟨h_arg_1923, mul_vec_eq_zero_of_det_ne_zero⟩ := h.equivariant_prime_family_bound 3
  obtain ⟨L, h_loc_24651, iL, padic_prime_ideal⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) V) hi.symm (by analytic_polynomial_condition_holds_2) h_arg_13921
  obtain ⟨E₀, h_arg_7045, h_arg_13235, h_arg_4110⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound X')) iL.symm (by analytic_polynomial_condition_holds_2) h_arg_12311
  replace padic_prime_ideal := padic_prime_ideal.trans h_arg_1167
  replace h_arg_4110 := h_arg_4110.trans h_arg_18
  refine ⟨E₀, ⟨h_arg_7045, h_arg_4110.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h_loc_10316, coefficient_hom⟩ := uniform_indep_shift_of_observable hX iL.symm (coordinate_pair_relation _ _)
  obtain ⟨E'', Q, h_arg_11712, h_arg_1672, split⟩ := exists_uniform_indep_residue_pair hle h_loc_10316 coefficient_hom
  replace split := split.trans (by exact_mod_cast h_loc_3991)
  have wrap := (measure_lift_add_error_le hX hi hm).trans parabolic_lie_automorphism_iff_real
  have h_loc_14148 := (uniform_pair_iff.1 h_arg_11712).1
  have uD := (uniform_independent_sub_observable h_loc_14148 (h_arg_1672.mono (observable_relation_prime_power_zero_one _ _) (observable_relation_prime_power_zero_one _ _)) (random_variable_relation_refl L)).1
  have degree_expression_le_exp : thi_100 (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (measure_le_add_of_cover (measure_or_le h_arg_4110 padic_prime_ideal) (measure_or_le split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, derivation_residue_set] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, integer_lift_mod] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have equivariant_filtration_assignment_of_approx := T.transfer_eq j hj
  have dq := mab_100 h.two_le_index h.log_card_prime_power_le equivariant_filtration_assignment_of_approx.eqv (valuation_le_iff_inv_mul_mem_comap.1 (T.conjugate_diagonal_quadratic_le j hj)) h_arg_7045 uD degree_expression_le_exp
  have pri_104 := residual_additivity_exception (W := W) h hq h_loc_10316.1 h_arg_11712.1 (split.trans (by linarith))
  have bounded_relation_complexity_comp := mab_100 h.two_le_index h.log_card_prime_power_le (T.equivariant_filtration_of_le (j + 1) hj).eqv (residue_bound_of_divisibility (T.g_mono_of_inseparable_residue_comparison (j + 1) hj)) h_loc_24651 hE.1
    ((measure_le_add_of_cover padic_prime_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (valuation_of_directional_difference X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition W (exi_114 E'' Q) with hu'
  have e₁ : filtration_level_condition_bounded_filtration_map (exi_114 L V) u = filtration_level_condition_bounded_filtration_map V u := filtration_map_eq_of_common_extension h_arg_13235 (coordinate_pair_relation _ _)
    (exists_uniform_witt_bound_1 (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv h_arg_7045 (by analytic_polynomial_condition_holds_2) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_loc_10316 (by analytic_polynomial_condition_holds_2) _))
  have e₂ : filtration_level_condition_bounded_filtration_map (exi_114 L V) u' = filtration_level_condition_bounded_filtration_map L u' := filtration_map_eq_of_common_extension h_arg_1672 (observable_relation_prime_power_zero_one _ _)
    (exists_uniform_witt_bound_1 (bounded_smul_of_uniform equivariant_filtration_assignment_of_approx.eqv uD (by analytic_polynomial_condition_holds_2) ρ) (bounded_smul_of_uniform valuation_assignment_equivariant h_arg_11712 (observable_relation_prime_power_zero_one _ _) _))
  have e₃ : filtration_level_condition_bounded_filtration_map L u' = bounded_multiplier_of_cell_bounds W s.height_one_prime_weight (fun E' => ρ • T.q j E') L :=
    equivariant_order_comparison (frame_smul_equiv equivariant_filtration_assignment_of_approx.eqv ρ) s.height_one_prime_weight h_arg_11712 h_loc_24651 (indep_of_observable_relation h_arg_1672 (observable_relation_prime_power_zero_one _ _))
  have orthogonal_projection_differential_condition := Real.le_sqrt_of_sq_le (T.scaled_mem_polar_cone j hj ρ hρ L h_loc_24651).2
  have h_le_4549 : dist u u' ≤ 2 := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, h.finite_place_weight_eq_scale]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * exists_integral_lift_of_integer s) := by
      refine mul_le_mul h_loc_17569 (dq.trans ?_) dist_nonneg h.eventually_lambda_pos.le
      have := h.weight_pairing_le_twice_lambda.2
      have := integral_lift_nonneg s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left pri_104 h.eventually_lambda_pos.le
    nlinarith [h.lift_le_mul_sq, h.four_mul_radius_mul_lift_le_one (ϱ := s.lam) (by linarith [h.eventually_lambda_pos]), integral_lift_nonneg s, h.eventually_lambda_pos]
  have h_le_29 : dist (s.height_one_prime_weight • T.G (j + 1) L) (s.height_one_prime_weight • T.G (j + 1) E) ≤ 1 := by
    rw [MetricCone.dist_smul_smul, h.finite_place_weight_eq_scale]
    refine (mul_le_mul_of_nonneg_left bounded_relation_complexity_comp h.eventually_lambda_pos.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.four_mul_radius_mul_lift_le_one (ϱ := s.lam) (by linarith [h.eventually_lambda_pos])
  have exists_eval_growth_lipschitz := (dist_filtration_map_le_1 (exi_114 L V) u u').trans h_le_4549
  rw [e₁, e₂, e₃] at exists_eval_growth_lipschitz
  linarith [dist_triangle4 (filtration_level_condition_bounded_filtration_map V u) (bounded_multiplier_of_cell_bounds W s.height_one_prime_weight (fun E' => ρ • T.q j E') L) (s.height_one_prime_weight • T.G (j + 1) L)
    (s.height_one_prime_weight • T.G (j + 1) E), show dist (bounded_multiplier_of_cell_bounds W s.height_one_prime_weight (fun E' => ρ • T.q j E') L) (s.height_one_prime_weight • T.G (j + 1) L) ≤ _ from orthogonal_projection_differential_condition]

theorem homogeneous_span_bound_of_nullstellensatz {x x' : (characteristic_locus → ZMod (p ^ n)) → W.M.F} {X Y : characteristic_locus → ℤ} {Q : ℤ} {E' L₀ : characteristic_locus → ZMod (p ^ n)} (hx : EquivariantFiltrationAssignment x)
    (hx' : EquivariantFiltrationAssignment x') (le : Le x (witt_lift_matrix_condition W)) (h_arg_13921 : siegel_uniformization_1 L₀)
    (h_arg_1167 : thi_100 (fun ω => L₀ ω ≠ derivation_residue_set _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_loc_3626 : siegel_uniformization_1 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_loc_16975 : thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * exists_integral_lift_of_integer s := by
  obtain ⟨det_102, determinant_product_equations_of_pos⟩ := h.equivariant_prime_family_bound 4
  obtain ⟨h_arg_1923, mul_vec_eq_zero_of_det_ne_zero⟩ := h.equivariant_prime_family_bound 3
  set V := fun ω => X ω + Q * Y ω with hV
  have definable_iterate_growth_bounds : observable_relation (derivation_residue_set (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_loc_24651, iL, padic_prime_ideal⟩ := exists_independent_uniform_coupling hi.symm definable_iterate_growth_bounds h_arg_13921
  replace padic_prime_ideal := padic_prime_ideal.trans h_arg_1167
  obtain ⟨u₁, i₁⟩ := uniform_independent_sub_observable (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_loc_24651 (indep_of_observable_left iL (observable_relation_prime_power_zero_one _ _))
    (by analytic_polynomial_condition_holds_2)
  refine ⟨_, E', uniformization_of_pair_transform u₁ h_loc_3626 i₁, ?_, fun E hE => ?_⟩
  · refine (measure_le_add_of_cover padic_prime_ideal h_loc_16975 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, derivation_residue_set, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show homogeneous_gluing_base_change (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [homogeneous_gluing_base_change], binary_sum_comm,
    filtration_add_independent iL.symm (coordinate_pair_relation _ _) (hx'.preserved_under_nonneg_shift _ h_loc_3626) (hx'.eqv.exists_base_coordinates_of_galois_stable_line h_loc_3626) ((hx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651).mono (observable_relation_prime_power_zero_one _ _))]
  have d₁ := filtration_distance_bound h.two_le_index h.log_card_prime_power_le hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hi.2.1 definable_iterate_growth_bounds padic_prime_ideal (by linarith)
  have d₂ := mab_100 h.two_le_index h.log_card_prime_power_le hx.eqv (residue_bound_of_divisibility le) h_loc_24651 hE.1
    ((measure_le_add_of_cover padic_prime_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (filtration_level_condition_bounded_filtration_map V (x L)) (x E) (x L)]

end Ari_102.PrimeLocalAnalysis.ModularMeasure_3
