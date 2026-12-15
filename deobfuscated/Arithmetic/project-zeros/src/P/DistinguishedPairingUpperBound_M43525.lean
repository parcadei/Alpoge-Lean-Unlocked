module

public import P.ArithmeticMeasureInductionBound_M37788
public import P.AlgebraicIndependentOfAdjoinEqTop_M87742
public import P.LinearIndependentPowersOfLeMinpolyDegr_M52477
public import P.WeightDensityVanishing_M69145
public import P.ExistsNormalizedGenericPoint_M45050
public import P.UniformizationOfEncodingBounds_M69489
public import P.CartanMatrixAPosDef_M25634
public import P.SizeLeOfBoundedFiltration_M79283

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArithmeticIntegration_1 ArithmeticMeasureIndices

theorem distinguished_pairing_upper_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.field_to_space F.p) - E.S.b F.distinguished_filtration (E.field_to_space F.p) ≤
        E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact realization_height_bound_1

set_option maxHeartbeats 800000 in
theorem scaled_measure_sqrt_error (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.distinguished_field_element_1 (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * isi_100 F.distinguished_field_element_1 * isi_100 (E.scaled_coordinate_measure F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := distinguished_pairing_upper_bound hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := arithmetic_measure_induction_bound hH (2 * k + 21) (k + 3)
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := filtration_pairing_error_bound hH (2 * k + 21) (k + 3)
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := exi_109 hH (k + 3)
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h5⟩ := chart_density_eq_zero_1 hH (2 * k + 21) (3 * k + 26)
  obtain ⟨polynomial_criterion_of_valuation_bounds, h_loc_9582⟩ := square_le_average_add_error hH (2 * k + 21) (2 * k + 18)
  obtain ⟨polynomial_elimination_of_local_criteria, h_loc_102⟩ := LocalMeasure_1.encoding_size_bounds (L := L)
  obtain ⟨rational_representation_exists, hlo_156⟩ := exists_uniform_different_bound_1 (L := L)
  obtain ⟨polynomial_degree_hypothesis_holds, h_loc_5274⟩ := exists_uniform_index_card_bound (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + polynomial_criterion_of_valuation_bounds + polynomial_elimination_of_local_criteria + rational_representation_exists + polynomial_degree_hypothesis_holds, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + polynomial_criterion_of_valuation_bounds + polynomial_elimination_of_local_criteria + rational_representation_exists + polynomial_degree_hypothesis_holds → E.AffineRelationSystem c' := fun c' h => hE.mono h
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_mem_666 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_mem_666.ne'
  have h_lt_1098 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_mem_666 n
  have h_loc_5685 : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (h_lt_1098 n)
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_mem_666).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (h_loc_5685 k)).le
  have first_period_eq : (0 : ℝ) < F.M := by have := F.one_le_cast_add_one; positivity
  have h_loc_8072 : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (uniform_pair_iff (E := F.X) (E' := fun ω k => F.sequence_index_bound k ω)).1 F.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨h_loc_3096, -⟩ := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).1 hXs
  obtain ⟨exists_map_of_commuting_action, h_arg_12298, -, -, trace_mul_nilpotent_eq_zero⟩ := h_loc_102 E (hO polynomial_elimination_of_local_criteria (by omega)) F
  have h_loc_20036 : isi_100 F.distinguished_field_element_1 ≤ E.Z :=
    ArithmeticIntegration_1.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) h_mem_666.le (hlo_156 E (hO rational_representation_exists (by omega)) F.m F.q F.y F.X exists_map_of_commuting_action hX)
  have h_le_8253 : F.common_zero_iff_of_span_eq ^ 2 ≤ E.Z ^ 2 := hlo_156 E (hO rational_representation_exists (by omega)) F.m F.q F.c F.X trace_mul_nilpotent_eq_zero hX
  have uniform_points_of_torsion_orbit_sum : isi_100 F.distinguished_filtration ≤ E.Z ^ (2 * k + 22) := by
    have h := h_loc_5274 E (hO polynomial_degree_hypothesis_holds (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.sequence_index_bound
      (by simpa using h_loc_8072) (fun _ => h_arg_12298) h_loc_3096
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, h_loc_22990⟩ := h5 E (hO curve_point_bound_of_auxiliary_bounds (by omega)) F h_loc_8072
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have h_le_1786 : F.common_zero_iff_of_span_eq ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul h_le_8253 (inv_anti₀ (h_lt_1098 _) hM1) (inv_nonneg.2 first_period_eq.le) (sq_nonneg _)
  have h_loc_5255 := h_loc_9582 E (hO polynomial_criterion_of_valuation_bounds (by omega)) F h_loc_8072
  have mem_of_coeff_mem : isi_100 F.FilteredCoefficientConditions ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine ArithmeticIntegration_1.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) (mul_pos two_pos (h_loc_5685 _)).le ?_
    rw [mul_pow, hV]
    nlinarith [h_loc_5685 (2 * k + 18)]
  have h_loc_5565 : (E.A : ℝ) * isi_100 F.FilteredCoefficientConditions ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * isi_100 F.FilteredCoefficientConditions ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left mem_of_coeff_mem (mul_pos hβ h_mem_666).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have h_loc_1336 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have h_le_3709 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [h_le_3709] at hD
  have h_le_2253 : dist F.disjoint_average_norm_dist_bounds (E.field_to_space F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.disjoint_average_norm_dist_bounds F.x' (E.field_to_space F.p)
    have h' := F.dist_field_image_le
    linarith
  have h_loc_6562 : E.S.compact_chart_density_gluing (E.field_to_space F.p) = 0 := density_field_to_space_eq_zero _
  have h_loc_7818 : E.S.compact_chart_density_gluing F.x' = 0 := density_field_to_space_eq_zero _
  have h_loc_17235 : E.S.compact_chart_density_gluing (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) = 0 := density_field_to_space_eq_zero _
  have h_loc_10297 : E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X)) = 0 :=
    (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties (E.scaled_coordinate_measure F.σ F.r F.X) (E.scaled_coordinate_measure F.σ F.r F.X)).2.1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : dist (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * isi_100 (E.scaled_coordinate_measure F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO integer_ring_criterion_of_saturation (by omega)) F.m F.r F.q F.σ F.X F.one_le_m F.r_le F.m_le_z F.m_le_n F.scale_witness F.sigma_le_beta_mul_z F.finite_matrix_identity_3
      F.gap_eq_zero_or_ge F.gap_le F.adm F.side F.conjugate_diagonal_quadratic_le hX
  have ha := (le_abs_self _).trans (ArithmeticIntegration_1.abs_sub_le_mul_dist F.distinguished_field_element_1 h_loc_10297 h_loc_17235)
  have scaled_corrections_mem_valuation_subring : isi_100 F.distinguished_field_element_1 * dist (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X)) (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) ≤
      isi_100 F.distinguished_field_element_1 * ((Real.sqrt E.N₁)⁻¹ * isi_100 (E.scaled_coordinate_measure F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← h_loc_1336, dist_comm]; exact mul_le_mul_of_nonneg_left exists_ad_nilpotent_eigenvector_of_row_pairings (matrix_norm_nonneg _)
  have hei_109 : ∀ j, E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) + (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.exp_ad_of_small_fixed_vector j) := fun j => h2 E (hO c2 (by omega)) F h_loc_8072 j
  haveI : Nonempty E.S.exists_alg_closed_valuation_extension.T.toCommensurableSublatticeFamily.X := ⟨E.S.exists_fixed_tripotent_of_idempotent 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ first_period_eq.ne'
  have blo_104 := Local_1.FiniteNonnegativeSum.pairing_weighted_sum_le E.S.exists_alg_closed_valuation_extension F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.exp_ad_of_small_fixed_vector (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) + (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.disjoint_average_norm_dist_bounds := by
    refine le_trans ?_ blo_104
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) + (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hei_109 j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.abs_pairing_sub_le_dist h_loc_22990 h_loc_6562)
  have h_loc_19758 := (le_abs_self _).trans (ArithmeticIntegration_1.abs_sub_le_mul_dist F.distinguished_filtration h_loc_22990 h_loc_7818)
  have h_le_2983 := h3 E (hO curve_point_vanishing_of_fiber_hypotheses (by omega)) F h_loc_8072
  have h_loc_6684 := h1 E (hO c1 (by omega)) F h_loc_8072
  have height_condition_finitely_generated_subfield : isi_100 F.distinguished_field_element_1 * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right h_loc_20036 (mul_nonneg he0 (h_loc_5685 3).le)
  have BinaryPolynomial_1 := mul_le_mul h_loc_20036 h_le_2253 dist_nonneg h_mem_666.le
  have finite_place_chordal_distance_properties := mul_le_mul uniform_points_of_torsion_orbit_sum hD dist_nonneg (h_lt_1098 _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have power_growth_estimate_of_le_pow : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (ArithmeticIntegration_1.inv_pow_le_inv_pow map_zeta_ratio (by omega : 3 ≤ 2 * k + 26)) h_mem_666.le).trans n1.le
  have polynomial_bound_by_sixth_power : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (ArithmeticIntegration_1.inv_pow_le_inv_pow map_zeta_ratio (by norm_num : 3 ≤ 8)) h_mem_666.le).trans n1.le
  have eight_mul_sq_le_add_three_cube : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (h_lt_1098 _).ne', one_mul]
    exact ArithmeticIntegration_1.inv_pow_le_inv_pow map_zeta_ratio (by norm_num)
  have mixed_sum_le_cube : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := ArithmeticIntegration_1.inv_pow_le_inv_pow map_zeta_ratio (by norm_num)
  have h_le_6555 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have has_maximal_galois_displacement := mul_le_mul_of_nonneg_left n1.le he0
  have weighted_value_condition := mul_le_mul_of_nonneg_left power_growth_estimate_of_le_pow he0
  have galois_extension_condition_3 := mul_le_mul_of_nonneg_left polynomial_bound_by_sixth_power he0
  have CoordinateDifferentiation := mul_le_mul_of_nonneg_left eight_mul_sq_le_add_three_cube he0
  have ContinuousDerivatives_1 := mul_le_mul_of_nonneg_left mixed_sum_le_cube he0
  have IntegralSpecialization_1 := mul_le_mul_of_nonneg_left h_le_6555 he0
  linarith [ha, hb, hc3, h_loc_19758, h_le_2983, h_loc_6684, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, has_maximal_galois_displacement, weighted_value_condition, galois_extension_condition_3, CoordinateDifferentiation, ContinuousDerivatives_1, IntegralSpecialization_1, h_loc_1336]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
