module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.SiegelFamilyCoordinateBound_M63324
public import P.LocalComp_M55680
public import P.WeightedSumLeOfMargin_M80867
public import P.EntropyCompUniform_M22827

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem logarithmic_expression_le : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, exists_bounded_projective_scaling v * ∑ i : Fin m,
          Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (rational_matrix_point_condition m : ℝ) * recursive_weight_bound + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : characteristic_locus → EquivariantDomainMap (normalized_weight_forms E) N, siegel_uniformization_1 X → ∀ B : FilteredNilpotentGenerators, B.Is X →
      -matrix_family_bilinear_form ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X) (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B) ≤
        5 * m * H X + 5 * κ * (rational_matrix_point_condition m : ℝ) * recursive_weight_bound +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  obtain ⟨C, c, h_loc_19368⟩ := ModularPushforward.modulus_approximation_finset
  refine ⟨C, c, ?_⟩
  intro w sc g h_le_4956 ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS E hreg hE R hR₁ hR₂ X hX B hB
  set power_bounds_of_rank_le := FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B with hnB
  have form_nonneg_of_mem : power_bounds_of_rank_le.mul_volume_ball_le_lintegral_of_circle_average = 0 := FilteredFiniteSums.fiber_action_zero (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.radius_eq_scaled_exp]
    exact mul_pos (by norm_num) (mul_pos g.beta_condition (Real.exp_pos _))
  have h_irred : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set adjoint_conjugate_bracket_coordinates : Fin 3 → Inv_100 w (EquivariantDomainMap (normalized_weight_forms E) N) := fun i =>
    Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N)) with h_loc_20426
  set h_loc_5327 := matrix_family_bilinear_form ((FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R adjoint_conjugate_bracket_coordinates).Y X) power_bounds_of_rank_le with h_le_2895
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates i).Y X)) power_bounds_of_rank_le ≤ h_loc_5327 := by
    have h := MeasureSum.siegel_family_coordinate_bound zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings h_irred R adjoint_conjugate_bracket_coordinates X power_bounds_of_rank_le form_nonneg_of_mem
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have h_loc_10250 : matrix_family_bilinear_form ((SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X) power_bounds_of_rank_le = 3 * h_loc_5327 := by
    have e : (SurjectiveParabolicLieEndomorphism (w := w) (normalized_weight_forms E) N ϖ R).Y X = (3 : ℝ≥0) • (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R adjoint_conjugate_bracket_coordinates).Y X := rfl
    rw [e, bilinear_form_smul_left, h_le_2895]
    norm_num
  have outside_exceptional_primes : ∀ i : Fin 3, (ϖ : ℝ) * ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * matrix_family_bilinear_form ((invariant_family_of_fiber (w := w) m (marked_fiber_triple i)
      (domain_weight_vector (normalized_weight_forms E) N)).Y X) power_bounds_of_rank_le) - ϖ * (m + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 3) ≤ matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates i).Y X)) power_bounds_of_rank_le := by
    intro i
    have h := h_loc_19368 w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS E hE R hR₁ hR₂ X hX B hB i
    have e : matrix_family_bilinear_form ((Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N))).Y X) power_bounds_of_rank_le =
        (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * matrix_family_bilinear_form ((invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N)).Y X) power_bounds_of_rank_le :=
      bilinear_form_smul_left _ _ _
    rw [e] at h
    exact h
  have h_loc_10960 : ∀ (i : Fin 3) (v : Fin 3), marked_fiber_triple i = faithful_killing_representation v →
      matrix_family_bilinear_form ((invariant_family_of_fiber (w := w) m (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N)).Y X) power_bounds_of_rank_le =
        -∑ j : Fin m, Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [FilteredFiniteSums.fiber_bilinear_form (marked_fiber_triple i) (domain_weight_vector (normalized_weight_forms E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => FiniteFiberFilter.normalized_weight_vector_apply E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, Ari_102.complex_function_condition_2.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        bilinear_map_mem_of_compatible v (lift_residue_array (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with h_loc_17124
  have eq_zero_of_rat_mul_integral := h_loc_10960 0 2 rfl
  have hf1 := h_loc_10960 1 1 rfl
  have hf2 := h_loc_10960 2 0 rfl
  have hc0 : ((bounded_weighted_family_estimate (marked_fiber_triple 0) : ℝ≥0) : ℝ) = 4 := by simp [bounded_weighted_family_estimate, marked_fiber_triple]
  have hc1 : ((bounded_weighted_family_estimate (marked_fiber_triple 1) : ℝ≥0) : ℝ) = 3 := by simp [bounded_weighted_family_estimate, marked_fiber_triple]
  have nor_101 : ((bounded_weighted_family_estimate (marked_fiber_triple 2) : ℝ≥0) : ℝ) = 3 := by simp [bounded_weighted_family_estimate, marked_fiber_triple]
  have hlo_200 := outside_exceptional_primes 0
  have level_ne_one := outside_exceptional_primes 1
  have exc_100 := outside_exceptional_primes 2
  rw [hc0, eq_zero_of_rat_mul_integral] at hlo_200
  rw [hc1, hf1] at level_ne_one
  rw [nor_101, hf2] at exc_100
  rw [Fin.sum_univ_three] at hA
  have h_ne_zero_218 : exists_bounded_projective_scaling 0 = 3 / 5 := by simp [exists_bounded_projective_scaling, A]; norm_num
  have h_loc_14980 : exists_bounded_projective_scaling 1 = 3 / 5 := by simp [exists_bounded_projective_scaling, A]; norm_num
  have h_loc_16491 : exists_bounded_projective_scaling 2 = 4 / 5 := by simp [exists_bounded_projective_scaling, A]; norm_num
  rw [Fin.sum_univ_three, h_ne_zero_218, h_loc_14980, h_loc_16491, ← FiniteFiberFilter.entropy_identity_product E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5)) ≤
      matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 0).Y X)) power_bounds_of_rank_le + matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 1).Y X)) power_bounds_of_rank_le +
        matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 2).Y X)) power_bounds_of_rank_le := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5)) / 3 ≤ h_loc_5327 := by
    have e : (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + prime_power_residue_family_condition.neg_mul_error_bound sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 0).Y X)) power_bounds_of_rank_le + matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 1).Y X)) power_bounds_of_rank_le +
          matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (ϖ • (adjoint_conjugate_bracket_coordinates 2).Y X)) power_bounds_of_rank_le) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ h_loc_5327 := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [h_loc_10250]
  linarith

end ExtendedRiemannHypothesis_1.Filter
