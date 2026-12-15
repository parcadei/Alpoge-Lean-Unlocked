module

public import P.NegMulErrorBound_M48366
public import P.DivScaleLeError_M64267
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.HeightLeOfSumBounds_M10499
public import P.SubgradientEstimateOfAntitone_M74261

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FlatUltrafilter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ResidueConditionMeasure

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {a b : ℕ → ℝ → ℝ≥0}


private theorem modulus_comparison_of_weight_le (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (SiegelAnalyticHypotheses : w.InvariantPairApproximation sc Q b) (J₂ : w.InvariantPairApproximation sc Q₂ a) {ζ : ResidueCellEstimate w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : modular_divisibility_data_condition_1 sc) {Z : characteristic_locus → ZMod Q₂} {X : characteristic_locus → ZMod q} (h_loc_11117 : siegel_uniformization_1 (exi_114 Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨int_109, hX, h_arg_5685⟩ := uniform_pair_iff.1 h_loc_11117
  obtain ⟨B, hB, h_arg_7269⟩ := exists_independent_subset_rank_bound (ZMod Q) (Loc.exi_114 int_109.1 hX.1)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_loc_5132 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono h_arg_7269 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation Z X)
  have h_loc_4040 : Indep Z (exi_114 B X) := (Indep.indep_pair_reassoc h_arg_7269 h_arg_5685).2
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨hB, hX, hBX⟩
  obtain ⟨h_loc_20016, -⟩ := Indep.finite_polynomial_system_estimate hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : characteristic_locus → ZMod Q := valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X) with h_arg_4861
  have h_loc_5294 : observable_relation C (exi_114 B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  obtain ⟨h_arg_6954, h_arg_2063⟩ := Indep.finite_polynomial_system_estimate int_109 h_loc_4040 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set hypersurface_coefficients : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X) with h_arg_10091
  have h_loc_3849 : Indep hypersurface_coefficients (exi_114 B X) := h_arg_2063
  have h_loc_22828 : observable_relation hypersurface_coefficients (exi_114 Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [hypersurface_coefficients, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  obtain ⟨h_loc_14607, h_loc_20039⟩ := Indep.finite_polynomial_system_estimate h_arg_6954 h_loc_3849 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : characteristic_locus → ZMod Q₂ := fun ω => hypersurface_coefficients ω - (((C ω).val : ℤ) : ZMod Q₂) with h_arg_7868
  have h_integrable_43 : Indep D (exi_114 B X) := h_loc_20039
  have h_loc_23688 : siegel_uniformization_1 D := h_loc_14607
  have h_le_1179 : Indep D C := Indep.mono h_integrable_43 (FiniteMeasureModels.random_variable_relation_refl _) h_loc_5294
  have h_loc_16078 : Indep D B := Indep.mono h_integrable_43 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one B X)
  have h_loc_22829 : siegel_uniformization_1 (exi_114 D C) := uniform_pair_iff.2 ⟨h_loc_23688, h_loc_20016, h_le_1179⟩
  have h_loc_6806 : valuation_of_directional_difference D (exists_uniform_adjoint_residual_bound C) = hypersurface_coefficients := by
    funext ω
    simp only [valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, D]
    ring
  obtain ⟨h_loc_22855, h_loc_24041⟩ := Indep.finite_polynomial_system_estimate h_loc_23688 h_integrable_43 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set infinite_place_bounds_1 : ZMod Q → ℤ := fun x => (x.val : ℤ) with h_ne_zero_697
  set E : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference D (infinite_place_bounds_1 ∘ B) with h_arg_13479
  have h_loc_10986 : Indep E (exi_114 B X) := h_loc_24041
  have h_loc_12803 : siegel_uniformization_1 E := h_loc_22855
  set ComplexMatrixHypotheses := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with h_le_6850
  have h_loc_20179 : ComplexMatrixHypotheses.mul_volume_ball_le_lintegral_of_circle_average = 0 := ExtendedRiemannHypothesis_1.FiniteIndexData.projection_coloring_eq_zero_2 B hB.1
  have h_loc_18090 : bou_100 (exi_114 B X) ComplexMatrixHypotheses := ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one B X) (bounded_parameter_set_of_loc hB.1)
  have h_loc_10098 : bou_100 (exi_114 B X) (ζ.Y X) := ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation B X) (ζ.fix X hX)
  have h_loc_10543 : bou_100 (exi_114 B X) (SiegelAnalyticHypotheses.Y C) := ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_5294 (SiegelAnalyticHypotheses.fix C h_loc_20016)
  have eventual_integrality_after_extension : bou_100 (exi_114 Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one Z X) (J₂.fix Z int_109))
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation Z X) (ζ.fix X hX))
  have h_loc_20313 : bou_100 (exi_114 Z X) (J₂.Y hypersurface_coefficients ⊞₂ ζ.Y X) :=
    ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_22828 (J₂.fix hypersurface_coefficients h_arg_6954))
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation Z X) (ζ.fix X hX))
  have relation_matrix_row_sum : (J₂.Y Z ⊞₂ ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, J₂.mean Z int_109, ζ.mean X hX]; ring
  have partial_derivative_relation_sum : (J₂.Y hypersurface_coefficients ⊞₂ ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, J₂.mean hypersurface_coefficients h_arg_6954, ζ.mean X hX]; ring
  have c1 := dist_add_right_bound (w := w) h_arg_7269.symm relation_matrix_row_sum partial_derivative_relation_sum eventual_integrality_after_extension h_loc_20313 (bounded_parameter_set_of_loc hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ ComplexMatrixHypotheses = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses) :=
    bounded_add_assoc h_loc_4040 (J₂.mean Z int_109) (J₂.fix Z int_109) h_loc_10098 h_loc_18090
  have r2 : (J₂.Y hypersurface_coefficients ⊞₂ ζ.Y X) ⊞₂ ComplexMatrixHypotheses = J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses) :=
    bounded_add_assoc h_loc_3849 (J₂.mean hypersurface_coefficients h_arg_6954) (J₂.fix hypersurface_coefficients h_arg_6954) h_loc_10098 h_loc_18090
  rw [r1, r2]
  have hcell : dist (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses) (ζ.Y X ⊞₂ ComplexMatrixHypotheses) ≤ 1 / sc.T := ζ.cell Q hQ h_loc_21966 SiegelAnalyticHypotheses B X h_loc_17673
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses)) (J₂.Y Z ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y hypersurface_coefficients ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) (J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses)) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have h_le_8379 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y hypersurface_coefficients ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses) = (J₂.Y hypersurface_coefficients ⊞₂ SiegelAnalyticHypotheses.Y C) ⊞₂ ComplexMatrixHypotheses :=
    (bounded_add_assoc h_loc_3849 (J₂.mean hypersurface_coefficients h_arg_6954) (J₂.fix hypersurface_coefficients h_arg_6954) h_loc_10543 h_loc_18090).symm
  have h_loc_20222 := joint_uniformization_modular_bound hT J₂ SiegelAnalyticHypotheses hab h_loc_22829 h_le_8379
  rw [h_loc_6806] at h_loc_20222
  have t2 : dist ((J₂.Y hypersurface_coefficients ⊞₂ SiegelAnalyticHypotheses.Y C) ⊞₂ ComplexMatrixHypotheses) ((J₂.Y D ⊞₂ SiegelAnalyticHypotheses.Y C) ⊞₂ ComplexMatrixHypotheses) ≤ 24 * sc.e + 16 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_loc_20222
  have matrix_submodule_bound_combined : (J₂.Y D ⊞₂ SiegelAnalyticHypotheses.Y C) ⊞₂ ComplexMatrixHypotheses = (J₂.Y D ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C := by
    rw [bounded_add_assoc h_integrable_43 (J₂.mean D h_loc_23688) (J₂.fix D h_loc_23688) h_loc_10543 h_loc_18090, binary_sum_comm (SiegelAnalyticHypotheses.Y C) ComplexMatrixHypotheses,
      ← bounded_add_assoc h_integrable_43 (J₂.mean D h_loc_23688) (J₂.fix D h_loc_23688) h_loc_18090 h_loc_10543]
  obtain ⟨hs1, det_eq_weight_two_minor, h_le_7763⟩ := subgradient_estimate_of_antitone hQ₂
  have h_le_2196 : H B ≤ sc.G := by
    have h1 := Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card hB.1
    rw [ZMod.card] at h1
    linarith [sc.cubic_splitting_bound]
  have hκ : ∀ c : ZMod Q, |((infinite_place_bounds_1 c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ h_loc_5132.ne', h_ne_zero_697]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have to_homogeneous_elimination_data := com_125.FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation_1 w J₂ h_loc_23688 hB.1 h_loc_16078 h_le_2196 infinite_place_bounds_1 hs1 hκ
  have hfp := approximation_exponent_le_1 hT det_eq_weight_two_minor h_le_7763
  have integral_base_of_positive_level : dist ((J₂.Y D ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C) ((J₂.Y E ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine to_homogeneous_elimination_data.trans ?_
    linarith
  have valuation_of_lie_reduction_1 : (J₂.Y E ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C = J₂.Y E ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses) := by
    rw [bounded_add_assoc h_loc_10986 (J₂.mean E h_loc_12803) (J₂.fix E h_loc_12803) h_loc_18090 h_loc_10543, binary_sum_comm ComplexMatrixHypotheses (SiegelAnalyticHypotheses.Y C)]
  have h_loc_11001 : ∀ ω, |((exists_uniform_adjoint_residual_bound X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_loc_2263 : Indep B (exists_uniform_adjoint_residual_bound X) := Indep.mono hBX (FiniteMeasureModels.random_variable_relation_refl _) (by
    intro ω ω' h; simp only [exists_uniform_adjoint_residual_bound, h])
  have h_loc_1740 := measure_lift_add_error_le hB h_loc_2263 h_loc_11001
  have h_subset_72 : ∀ ω, exists_uniform_adjoint_residual_bound C ω = exists_uniform_adjoint_residual_bound B ω + exists_uniform_adjoint_residual_bound X ω → E ω = Z ω := by
    intro ω hω
    have h_loc_10146 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [exists_uniform_adjoint_residual_bound] using this
    simp only [E, D, hypersurface_coefficients, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, Function.comp, infinite_place_bounds_1]
    rw [h_loc_10146]
    ring
  have h_loc_6861 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound E ω ≠ exists_uniform_adjoint_residual_bound Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (Ari_102.number_field_zeta_condition.ResidueDistributions.event_functional_mono fun ω h => ?_) h_loc_1740
    intro hω
    apply h
    simp only [exists_uniform_adjoint_residual_bound] at hω ⊢
    rw [h_subset_72 ω hω]
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := subgradient_estimate_of_antitone hQ
  have orbit_height := com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w J₂ J₂ h_loc_12803 int_109 tangent_size_one_of_height_axioms h_loc_6861
  have hfq := approximation_exponent_le_1 hT rat_norm_inv_two_le_one hq3
  have polynomial_criterion_of_valuation_reduction : dist (J₂.Y E ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) (J₂.Y Z ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine orbit_height.trans ?_
    linarith
  rw [t1] at s2
  rw [matrix_submodule_bound_combined] at t2
  rw [← valuation_of_lie_reduction_1] at polynomial_criterion_of_valuation_reduction
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses)) (J₂.Y Z ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) (J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (SiegelAnalyticHypotheses.Y C ⊞₂ ComplexMatrixHypotheses)) ((J₂.Y E ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C)
    (J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C) ((J₂.Y D ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C)
    (J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses))
  have analytic_complexity_bound := dist_triangle ((J₂.Y D ⊞₂ ComplexMatrixHypotheses) ⊞₂ SiegelAnalyticHypotheses.Y C) ((J₂.Y hypersurface_coefficients ⊞₂ SiegelAnalyticHypotheses.Y C) ⊞₂ ComplexMatrixHypotheses)
    (J₂.Y hypersurface_coefficients ⊞₂ (ζ.Y X ⊞₂ ComplexMatrixHypotheses))
  rw [dist_comm] at polynomial_criterion_of_valuation_reduction integral_base_of_positive_level t2
  have szp_100 := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add polynomial_criterion_of_valuation_reduction (le_trans d3 (add_le_add integral_base_of_positive_level
    (le_trans analytic_complexity_bound (add_le_add t2 s2)))))))
  refine szp_100.trans (le_of_eq ?_)
  ring

theorem ordered_pair_approximation_scale_bound (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.InvariantPairApproximation sc Q a)
    (h_arg_14195 : w.InvariantPairApproximation sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a)
    {ζ : ResidueCellEstimate w sc q b} (hζ : ResidueMomentBounds ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) :
    Le (residue_shift_2 Q q) J.toEquivariantApproximation.toInv_100 ζ.toInv_100 (neg_mul_error_bound sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_le_5470 => ?_⟩
  have h_loc_20222 : (fun o => residue_shift_2 Q q (A o) (X o)) = valuation_of_directional_difference A (exists_uniform_adjoint_residual_bound X) := by
    funext o; simp [residue_shift_2, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => residue_shift_2 Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ neg_mul_error_bound sc 1
  rw [h_loc_20222]
  obtain ⟨h_loc_22210, -, h_arg_11024⟩ := ModularMeasure_8.ultrascale_error_log_bounds hT h_loc_21966
  obtain ⟨-, -, h_arg_13620⟩ := ModularMeasure_8.ultrascale_error_log_bounds hT h_le_3885
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_arg_7897, h_le_8544, -⟩ := exists_residue_cell_with_moment_bounds hT h_loc_21966 J
  have hY : ∀ V, h_arg_7897.Y V = J.Y V := fun V => congrFun (congrArg Inv_100.Y h_le_8544) V
  have h_loc_16997 : siegel_uniformization_1 (exi_114 A X) := h_le_5470
  obtain ⟨hA, hX, h_arg_4933⟩ := uniform_pair_iff.1 h_loc_16997
  obtain ⟨W₀, hW, h_arg_4631⟩ := exists_independent_subset_rank_bound (ZMod Q₂) (Loc.exi_114 hA.1 hX.1)
  obtain ⟨h_arg_10382, h_loc_4627⟩ := Indep.finite_polynomial_system_estimate hA h_arg_4933 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : characteristic_locus → ZMod Q := valuation_of_directional_difference A (exists_uniform_adjoint_residual_bound X) with h_arg_7001
  have h_loc_7495 : siegel_uniformization_1 A' := h_arg_10382
  have h_loc_20020 : Indep A' X := h_loc_4627
  have h_loc_4435 : observable_relation A' (exi_114 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_894 : observable_relation (exi_114 A' X) (exi_114 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_56 : Indep W₀ (exi_114 A' X) := Indep.mono h_arg_4631 (FiniteMeasureModels.random_variable_relation_refl _) h_loc_894
  have h_loc_14778 : Indep (exi_114 W₀ A) X := (Indep.indep_pair_reassoc h_arg_4631 h_arg_4933).1
  have h_loc_858 : Indep (exi_114 W₀ A') X := (Indep.indep_pair_reassoc h_loc_56 h_loc_20020).1
  have h_le_6360 : Indep W₀ A := Indep.mono h_arg_4631 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one A X)
  have h_loc_14745 : Indep W₀ A' := Indep.mono h_loc_56 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one A' X)
  have h_loc_10547 : siegel_uniformization_1 (exi_114 W₀ A) := uniform_pair_iff.2 ⟨hW, hA, h_le_6360⟩
  have h_loc_3731 : siegel_uniformization_1 (exi_114 W₀ A') := uniform_pair_iff.2 ⟨hW, h_loc_7495, h_loc_14745⟩
  set SubmoduleExpr := witt_lift_matrix_condition w.A.toNormalizedMeasureAction W₀ with h_le_891
  have h_loc_12 : SubmoduleExpr.mul_volume_ball_le_lintegral_of_circle_average = 0 := ExtendedRiemannHypothesis_1.FiniteIndexData.projection_coloring_eq_zero_2 W₀ hW.1
  have h_loc_2398 : bou_100 (exi_114 W₀ A) SubmoduleExpr := ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one W₀ A) (bounded_parameter_set_of_loc hW.1)
  have h_loc_2537 : bou_100 (exi_114 W₀ A') SubmoduleExpr := ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one W₀ A') (bounded_parameter_set_of_loc hW.1)
  have fx : bou_100 (exi_114 A X) (J.Y A ⊞₂ ζ.Y X) :=
    ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one A X) (J.fix A hA))
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation A X) (ζ.fix X hX))
  have fx' : bou_100 (exi_114 A X) (J.Y A' ⊞₂ ζ.Y X) :=
    ModularMeasures.exists_uniform_witt_bound_1 (ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_4435 (J.fix A' h_loc_7495))
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation A X) (ζ.fix X hX))
  have homogeneous_relation_matrix : (J.Y A ⊞₂ ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, J.mean A hA, ζ.mean X hX]; ring
  have h_loc_10280 : (J.Y A' ⊞₂ ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, J.mean A' h_loc_7495, ζ.mean X hX]; ring
  have c0 := dist_add_right_bound (w := w) h_arg_4631.symm homogeneous_relation_matrix h_loc_10280 fx fx' (bounded_parameter_set_of_loc hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr = (J.Y A ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X :=
    bounded_add_rearrange h_loc_14778 (J.mean A hA) h_loc_12
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation W₀ A) (J.fix A hA)) h_loc_2398 (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr = (J.Y A' ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X :=
    bounded_add_rearrange h_loc_858 (J.mean A' h_loc_7495) h_loc_12
      (ModularMeasure_8.bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation W₀ A') (J.fix A' h_loc_7495)) h_loc_2537 (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := h_arg_7897.cell Q₂ hQ₂ h_arg_13620 h_arg_3066 W₀ A h_loc_10547
  have nor_101 := h_arg_7897.cell Q₂ hQ₂ h_arg_13620 h_arg_3066 W₀ A' h_loc_3731
  rw [hY] at hc1 nor_101
  obtain ⟨h_loc_8499, h_loc_5685⟩ := Indep.finite_polynomial_system_estimate hW h_arg_4631 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference W₀ (exists_uniform_adjoint_residual_bound A) with h_arg_9428
  have h_loc_15641 : siegel_uniformization_1 Z := h_loc_8499
  have h_loc_20697 : Indep Z (exi_114 A X) := h_loc_5685
  have h_loc_11117 : Indep Z X := Indep.mono h_loc_20697 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation A X)
  have h_loc_12578 : siegel_uniformization_1 (exi_114 Z X) := uniform_pair_iff.2 ⟨h_loc_15641, hX, h_loc_11117⟩
  have h_loc_4952 : observable_relation Z (exi_114 W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  obtain ⟨h_arg_8384, -⟩ := Indep.finite_polynomial_system_estimate hW h_loc_56 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : characteristic_locus → ZMod Q₂ := valuation_of_directional_difference W₀ (exists_uniform_adjoint_residual_bound A') with h_arg_10137
  have h_loc_6996 : siegel_uniformization_1 Z' := h_arg_8384
  have h_loc_20265 : observable_relation Z' (exi_114 W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have lift_compatibility_of_intertwining : (h_arg_3066.Y Z ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr = (h_arg_3066.Y Z ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X :=
    bounded_add_rearrange h_loc_14778 (h_arg_3066.mean Z h_loc_15641) h_loc_12 (ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_4952 (h_arg_3066.fix Z h_loc_15641)) h_loc_2398 (ζ.fix X hX)
  have level_subgroup_of_matrix_and_polynomial : (h_arg_3066.Y Z' ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr = (h_arg_3066.Y Z' ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X :=
    bounded_add_rearrange h_loc_858 (h_arg_3066.mean Z' h_loc_6996) h_loc_12 (ModularMeasure_8.bounded_parameter_of_observable_relation h_loc_20265 (h_arg_3066.fix Z' h_loc_6996)) h_loc_2537
      (ζ.fix X hX)
  have h_loc_9143 := modulus_comparison_of_weight_le hab h_arg_14195 h_arg_3066 (ζ := ζ) hQ h_arg_11024 hQ₂ hT h_loc_12578
  obtain ⟨h_arg_6954, -⟩ := Indep.finite_polynomial_system_estimate h_loc_15641 h_loc_11117 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have h_loc_8130 : siegel_uniformization_1 (valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X)) := h_arg_6954
  have h_loc_11001 : ∀ ω, |((exists_uniform_adjoint_residual_bound X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [exists_uniform_adjoint_residual_bound, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_loc_6932 : Indep A (exists_uniform_adjoint_residual_bound X) := Indep.mono h_arg_4933 (FiniteMeasureModels.random_variable_relation_refl _) (by
    intro ω ω' h; simp only [exists_uniform_adjoint_residual_bound, h])
  have h_loc_1740 := measure_lift_add_error_le hA h_loc_6932 h_loc_11001
  have h_loc_13196 : ∀ ω, exists_uniform_adjoint_residual_bound A' ω = exists_uniform_adjoint_residual_bound A ω + exists_uniform_adjoint_residual_bound X ω → Z' ω = valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X) ω := by
    intro ω hω
    have h_loc_10146 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [exists_uniform_adjoint_residual_bound] using this
    simp only [Z', Z, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
    rw [h_loc_10146]
    ring
  have h_loc_17622 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X)) ω ≠ exists_uniform_adjoint_residual_bound Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (Ari_102.number_field_zeta_condition.ResidueDistributions.event_functional_mono fun ω h => ?_) h_loc_1740
    intro hω
    apply h
    simp only [exists_uniform_adjoint_residual_bound] at hω ⊢
    rw [h_loc_13196 ω hω]
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := subgradient_estimate_of_antitone hQ
  have orbit_height := com_125.FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w h_arg_3066 h_arg_3066 h_loc_8130 h_loc_6996 tangent_size_one_of_height_axioms h_loc_17622
  have hfq := approximation_exponent_le_1 hT rat_norm_inv_two_le_one hq3
  have e1 : dist ((J.Y A ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ((h_arg_3066.Y Z ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((h_arg_3066.Y Z ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ((h_arg_3066.Y (valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X)) ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← lift_compatibility_of_intertwining]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_loc_9143
  have spe_100 : dist ((h_arg_3066.Y (valuation_of_directional_difference Z (exists_uniform_adjoint_residual_bound X)) ⊞₂ ζ.Y X) ⊞₂ SubmoduleExpr) ((h_arg_3066.Y Z' ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← level_subgroup_of_matrix_and_polynomial]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine orbit_height.trans ?_
    linarith
  have finite_prime_condition_of_max_valuation_diff : dist ((h_arg_3066.Y Z' ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ SubmoduleExpr) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact nor_101
  have szp_100 := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add spe_100 finite_prime_condition_of_max_valuation_diff)))))
  refine szp_100.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have h_le_8201 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.linear_count_le_log_cube
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have h_le_5548 : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) adj_101.le
  have hfin := large_error_le_neg_mul_error hT
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FlatUltrafilter
