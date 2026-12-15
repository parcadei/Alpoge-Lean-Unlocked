import P.PrimeResidueOfResidueMeasure_M44110
import P.PairingSingletonEqIntegral_M11882
import P.AlgebraicIndependentOfAdjoinEqTop_M78089

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.prime_power_coordinate_dist_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem compatible_field_section_one (hV : residue_measure_condition_3) (h_loc_20193 : height_transfer_prime_residue_bound) : prime_power_coordinate_dist_bound := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_2021, -, -, -, residue_pair_value_1, h_loc_24619, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz int_109 hp
  have h_loc_8439 : 0 ≤ z α := S.nonneg_of_sq_le _ hz
  obtain ⟨g, hg⟩ := h_arg_2021 (Z α) (z α) π int_109 h_loc_8439
  obtain ⟨fL, lL, inst_normalized_inverse_data_linear, hL⟩ := S.prime_finset_condition_3 (z α) hz j
  obtain ⟨y, exists_map_of_commuting_action, exists_gl_of_dyadic_inverse, ny, ly⟩ := RealScaleEstimates.exists_nonzero_smul_of_common_image d (fL.aeval_preserves_congruence g) ξ
  refine ⟨y, exists_map_of_commuting_action, ly _ (RealScaleEstimates.bounded_filtration_permute lL g), ?_, ?_⟩
  · rw [d.degree_invariant_of_weight_parity g fL] at exists_gl_of_dyadic_inverse
    exact exists_gl_of_dyadic_inverse.trans (mul_le_mul_of_nonneg_left inst_normalized_inverse_data_linear ξ.coe_nonneg)
  intro P hP E hE
  have h_loc_8148 := S.moment_bounds_of_normalization P hP
  obtain ⟨inverse_matrix_relations, h_loc_1940, h_arg_1620⟩ := hL P hP
  have loc : Loc (PrimeLocalAnalysis.sized_of_auxiliary_bounds (z α) 0) := ⟨_, PrimeLocalAnalysis.depends_on_single_coordinate (z α) 0⟩
  have h1 := h_loc_24619 _ _ _ _ h_loc_1940 (fun _ => loc) g
  have hoff : uniform_polynomial_criterion (permute_configuration g fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds (z α) 0) (fun _ : Unit => Z α) π := by
    unfold uniform_polynomial_criterion permute_configuration
    simpa using hg
  have h_loc_21736 := residue_pair_value_1 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (PrimeResidueDistribution.only α)
  have mab_100 := h_loc_20193 S (fun _ : Unit => Z α) P (fun u => prime_power_lift_condition_reindex g (inverse_matrix_relations u)) (E ∘ PrimeResidueDistribution.only α)
      (S.weight_eq_inv_fourth + π) p
    (Pi.single ((), j) 1) hP h_loc_21736 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at mab_100
  have valuation_aeval_eq_one_map : g • S.ζ P inverse_matrix_relations (Pi.single ((), j) 1) =
      S.ζ P (fun u => prime_power_lift_condition_reindex g (inverse_matrix_relations u)) (Pi.single ((), j) 1) :=
    h_loc_8148.modular_action_equivariance inverse_matrix_relations _ g h_loc_1940.1
  have bounded_complexity_polynomial_locus : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ PrimeResidueDistribution.only α) (Pi.single ((), j) 1) :=
    PrimeResidueDistribution.single_coordinate_reindex h_loc_8148 hE.1 (α, j) 1
  have cont_diff_at_smul_fderiv_apply : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← h_loc_8148.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j)) =
      ξ • (A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j)) := by
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, DenseRationalPlaceSystem.residue_map_permute]
  have t1 : dist (A.map_105 P y) (A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j))) ≤ 2 :=
    ((DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j)))
      (g • S.ζ P inverse_matrix_relations (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, ((A.res P).isometry_configuration_permutation g).dist_eq]
    exact h_arg_1620
  have t2 : dist ((A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p) := by
    rw [bounded_complexity_polynomial_locus]
    calc _ ≤ dist ((A.res P).aeval_preserves_congruence g (A.map_105 P (S.lift (z α) j)))
          (g • S.ζ P inverse_matrix_relations (Pi.single ((), j) 1)) +
          dist (g • S.ζ P inverse_matrix_relations (Pi.single ((), j) 1))
              (S.ζ P (E ∘ PrimeResidueDistribution.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p) := by
          exact add_le_add iso (by rw [valuation_aeval_eq_one_map]; exact mab_100)
  calc dist (A.map_105 P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.map_105 P y) (A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j))) +
        dist (A.map_105 P (ξ • A.toNormalizedMeasureAction.aeval_preserves_congruence g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, cont_diff_at_smul_fderiv_apply, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) + 2 := by ring

theorem primary_condition_holds : primary_condition := fun hV _ h_loc_20193 _ => compatible_field_section_one hV h_loc_20193

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.prime_power_coordinate_dist_bound
