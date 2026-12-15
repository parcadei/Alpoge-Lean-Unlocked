module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.SumLogPlaceBound_M43910
public import P.DifferentialFamilyEstimate_M78483
public import P.ConfigurationMapNormalization_M39691
public import P.ExtrapolationNonneg_M88004
public import P.GaloisSectionEstimate_M12655
public import P.ProfileSqMulExpNegLe_M63852
public import P.LogMulLeOfFactorialBound_M88770
public import P.ExistsThresholdForGaloisError_M47746
public import P.GaloisPrimeWeightNonneg_M24371
public import P.DegreeNonnegOfRankZero_M99746

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntegralGaloisExtension

theorem coordinate_representation_binop {ι κ : Type} [Fintype ι] (s : Finset κ) (indexed_substitution_condition matrix_regularity differential_function_space h_arg_7373 SmoothHypersurfaces_1 : ι → ℝ) (wt upper_half_plane_twist : κ → ℝ)
    (idx FiniteRelationWitnesses : κ → ι → ℝ) (I a₀ G n ScaledAdjointPair_1 f coordinate_ratio_bound assemble_modular_levels D real_linear_combination lq h_arg_11350 h_loc_2072 exists_square_decomposition_of_quartic rational_coefficient_bound NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (h_le_4437 : 0 ≤ h_loc_2072) (h_loc_24907 : 0 ≤ NE) (h_le_7173 : ∀ b, 0 ≤ matrix_regularity b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (h_loc_18314 : ∀ b, indexed_substitution_condition b + matrix_regularity b * h_arg_7373 b / G - assemble_modular_levels ≤ SmoothHypersurfaces_1 b)
    (h_loc_18941 : ∀ b, G * n * ScaledAdjointPair_1 - differential_function_space b - G * n * f * coordinate_ratio_bound ≤ h_arg_7373 b)
    (h_loc_13512 : ∀ b, SmoothHypersurfaces_1 b = ∑ p ∈ s, wt p * idx p b)
    (exists_chain_preimage : ∀ p ∈ s, ∀ b, a₀ * idx p b - upper_half_plane_twist p ≤ FiniteRelationWitnesses p b)
    (h_loc_8553 : ∑ p ∈ s, wt p * ∑ b, FiniteRelationWitnesses p b ≤
      D - real_linear_combination * a₀ * ∑ b, matrix_regularity b + h_loc_2072 / 2 * a₀ * rational_coefficient_bound + I * a₀ / (3 * t))
    (hr : lq - n * ScaledAdjointPair_1 - h_arg_11350 - h_loc_2072 ≤ real_linear_combination) (exh_100 : h_arg_11350 + h_loc_2072 + n * f * coordinate_ratio_bound ≤ exists_square_decomposition_of_quartic)
    (hce : assemble_modular_levels ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * upper_half_plane_twist p ≤ a₀ / (3 * t)) (hsq : rational_coefficient_bound ≤ G * NE) :
    ∑ b, indexed_substitution_condition b ≤ D / a₀ - lq * ∑ b, matrix_regularity b + ∑ b, (matrix_regularity b * differential_function_space b / G + exists_square_decomposition_of_quartic * matrix_regularity b) + G * h_loc_2072 * NE + I / t := by
  have h_le_5326 : 0 ≤ ∑ b, matrix_regularity b := Finset.sum_nonneg fun b _ => h_le_7173 b
  have spe_100 : ∑ b, ∑ p ∈ s, wt p * FiniteRelationWitnesses p b = ∑ p ∈ s, wt p * ∑ b, FiniteRelationWitnesses p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, SmoothHypersurfaces_1 b ≤ ∑ p ∈ s, wt p * ∑ b, FiniteRelationWitnesses p b + I * ∑ p ∈ s, wt p * upper_half_plane_twist p := by
    have e1 : a₀ * ∑ b, SmoothHypersurfaces_1 b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [h_loc_13512 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (FiniteRelationWitnesses p b + upper_half_plane_twist p) =
        ∑ p ∈ s, wt p * ∑ b, FiniteRelationWitnesses p b + I * ∑ p ∈ s, wt p * upper_half_plane_twist p := by
      simp only [mul_add, Finset.sum_add_distrib, spe_100, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [exists_chain_preimage p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, SmoothHypersurfaces_1 b ≤ D - real_linear_combination * a₀ * ∑ b, matrix_regularity b + h_loc_2072 / 2 * a₀ * rational_coefficient_bound + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have root_relations : ∑ b, SmoothHypersurfaces_1 b ≤ D / a₀ - real_linear_combination * ∑ b, matrix_regularity b + h_loc_2072 / 2 * rational_coefficient_bound + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - real_linear_combination * ∑ b, matrix_regularity b + h_loc_2072 / 2 * rational_coefficient_bound + 2 * (I / (3 * t))) =
        D - real_linear_combination * a₀ * ∑ b, matrix_regularity b + h_loc_2072 / 2 * a₀ * rational_coefficient_bound + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have h_loc_11788 : ∀ b, indexed_substitution_condition b ≤ SmoothHypersurfaces_1 b - n * ScaledAdjointPair_1 * matrix_regularity b + matrix_regularity b * differential_function_space b / G + n * f * coordinate_ratio_bound * matrix_regularity b + assemble_modular_levels := by
    intro b
    have h2 : matrix_regularity b * (G * n * ScaledAdjointPair_1 - differential_function_space b - G * n * f * coordinate_ratio_bound) ≤ matrix_regularity b * h_arg_7373 b :=
      mul_le_mul_of_nonneg_left (h_loc_18941 b) (h_le_7173 b)
    have h3 : matrix_regularity b * (G * n * ScaledAdjointPair_1 - differential_function_space b - G * n * f * coordinate_ratio_bound) / G ≤ matrix_regularity b * h_arg_7373 b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : matrix_regularity b * (G * n * ScaledAdjointPair_1 - differential_function_space b - G * n * f * coordinate_ratio_bound) / G =
        n * ScaledAdjointPair_1 * matrix_regularity b - matrix_regularity b * differential_function_space b / G - n * f * coordinate_ratio_bound * matrix_regularity b := by
      field_simp
    linarith [h_loc_18314 b]
  have hsum : ∑ b, indexed_substitution_condition b ≤ ∑ b, SmoothHypersurfaces_1 b - n * ScaledAdjointPair_1 * ∑ b, matrix_regularity b + ∑ b, matrix_regularity b * differential_function_space b / G +
      n * f * coordinate_ratio_bound * ∑ b, matrix_regularity b + I * assemble_modular_levels := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h_loc_11788 b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - h_arg_11350 - h_loc_2072) * ∑ b, matrix_regularity b ≤ (real_linear_combination + n * ScaledAdjointPair_1) * ∑ b, matrix_regularity b :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_5326
  have hl' : (h_arg_11350 + h_loc_2072 + n * f * coordinate_ratio_bound) * ∑ b, matrix_regularity b ≤ exists_square_decomposition_of_quartic * ∑ b, matrix_regularity b := mul_le_mul_of_nonneg_right exh_100 h_le_5326
  have h_loc_12517 : I * assemble_modular_levels ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have h_le_1978 : h_loc_2072 / 2 * rational_coefficient_bound ≤ G * h_loc_2072 * NE := by
    have h1 : h_loc_2072 / 2 * rational_coefficient_bound ≤ h_loc_2072 / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * h_loc_2072 * NE := by positivity
    nlinarith
  have e1 : ∑ b, (matrix_regularity b * differential_function_space b / G + exists_square_decomposition_of_quartic * matrix_regularity b) = ∑ b, matrix_regularity b * differential_function_space b / G + exists_square_decomposition_of_quartic * ∑ b, matrix_regularity b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have finite_prime_condition_of_max_valuation_diff : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem galois_prime_weight_estimate {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    shifted_correlation (galois_prime_weight L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.lie_102, GeneratedFunctionAlgebra.w.log_place_weight p.1 * prime_weighted_average (p.1.1.P : ℕ) (R.L' p).DifferentialGeneratingSystem ((R.q₀ : ℝ) ^ 2) U f := by
  rw [weighted_prime_sum_expansion, R.sum_log_place_bound (fun P c => prime_weighted_average P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end IntegralGaloisExtension

open Classical in
theorem AuxiliaryParameterBounds.prime_specialization_of_uniformizer (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) (hR : galois_number_field_condition_5 L) (hC : is_admissible_shift (galois_prime_weight L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      ∑ b, shifted_function_average (galois_prime_weight L) K₀ (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) ≤
        GeneratedFunctionAlgebra.D / (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x) - Real.log GeneratedFunctionAlgebra.q * ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) +
          ∑ b, (interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) *
              paired_integrals_eq_diagonal (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log GeneratedFunctionAlgebra.x ^ 2 * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) + GeneratedFunctionAlgebra.I / Real.sqrt GeneratedFunctionAlgebra.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := AuxiliaryParameterBounds.differential_family_estimate hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_arg_5990 (le_of_max_le_left h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_arg_5990 (le_of_max_le_right h_arg_5637) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, hx₃⟩ := IntegralGaloisExtension.log_mul_le_of_factorial_bound (L := L) β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  obtain ⟨x₄, h_loc_5082⟩ := IntegralGaloisExtension.exists_threshold_for_galois_error (L := L) β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B C
  obtain ⟨x₅, h_le_6206⟩ := IntegralGaloisExtension.sum_log_place_weight_bound (L := L) β₀ A a K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun GeneratedFunctionAlgebra R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have h_le_4468 : x₄ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have h_loc_6051 : x₅ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have h_loc_5320 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have nonvanishing_on_closed_ball_of_frequently := hx₁ GeneratedFunctionAlgebra R hx1
  obtain ⟨exists_chain_preimage, -⟩ := hx₂ GeneratedFunctionAlgebra R hx2
  have exh_100 := hx₃ GeneratedFunctionAlgebra R hx3
  have hce := h_loc_5082 GeneratedFunctionAlgebra R h_le_4468
  have hfe := h_le_6206 GeneratedFunctionAlgebra R h_loc_6051
  have h_loc_23513 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hxpos : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hT : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power]
  have hme_102 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h := le_trans hme_102 GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have ha₀ : 0 < GeneratedFunctionAlgebra.a₀ := by
    show 0 < GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ GeneratedFunctionAlgebra.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) GeneratedFunctionAlgebra.exists_normal_closure_valuations.lower_scale_ge
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) GeneratedFunctionAlgebra.log_bound_6
  have h_cont_47 : 0 < R.exists_integral_tuple_of_valuation_bound := div_pos hη (by exact_mod_cast R.initial_bound_pos_1)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.one_le_height_constant
    nlinarith [R.parameter_nonneg]
  have hxq : GeneratedFunctionAlgebra.x < R.q₀ := by
    calc GeneratedFunctionAlgebra.x = GeneratedFunctionAlgebra.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.generator_pow_le_threshold
  have h_loc_18130 : Real.log GeneratedFunctionAlgebra.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.pos
  have int_109 : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have h_loc_20222 : ∀ c p, 0 ≤ galois_prime_weight L c p := by
    intro c p
    unfold galois_prime_weight
    split_ifs <;> positivity
  have hF := fun b => IntegralGaloisExtension.group_profile_support_bounds R h_loc_23513 b
  have h_le_7173 : ∀ b, 0 ≤ interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg h_loc_23513)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.lie_102, 0 ≤ GeneratedFunctionAlgebra.w.log_place_weight p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card GeneratedFunctionAlgebra.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin GeneratedFunctionAlgebra.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) :=
          Finset.sum_le_sum fun τ _ => IntegralGaloisExtension.profile_sq_mul_exp_neg_le h_loc_23513 ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := IntegralGaloisExtension.coordinate_representation_binop (ι := Fin GeneratedFunctionAlgebra.I) (κ := R.supp) R.lie_102
    (fun b => shifted_function_average (galois_prime_weight L) K₀ (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b))
    (fun b => interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b)) (fun b => paired_integrals_eq_diagonal (Real.log GeneratedFunctionAlgebra.x) (GeneratedFunctionAlgebra.ControlledFiberMap b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound (Real.log R.q₀) GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ u)
    (fun b => shifted_correlation (galois_prime_weight L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.galois_basis_weight b) (R.galois_basis_weight b))
    (fun p => GeneratedFunctionAlgebra.w.log_place_weight p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (R.L' p).measure_scale_2 ((R.L' p).preserves_product_and_polynomial - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈GeneratedFunctionAlgebra.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).arithmetic_measure_constant + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => prime_weighted_average (p.1.1.P : ℕ) (R.L' p).DifferentialGeneratingSystem ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.galois_basis_weight b))
    (fun p b => (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b))
    (GeneratedFunctionAlgebra.I : ℝ) GeneratedFunctionAlgebra.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (GeneratedFunctionAlgebra.sc.n : ℝ) (Real.log R.q₀) R.exists_integral_tuple_of_valuation_bound
    (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (GeneratedFunctionAlgebra.sc.n : ℝ) ^ 2 * (((GeneratedFunctionAlgebra.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log GeneratedFunctionAlgebra.x) / 10))
    GeneratedFunctionAlgebra.D (R.r' * Real.log Q) (Real.log GeneratedFunctionAlgebra.q) (3 * Real.log GeneratedFunctionAlgebra.sc.lo) (Real.log Q) (Real.log GeneratedFunctionAlgebra.x ^ 2)
    (∑ ν : Fin GeneratedFunctionAlgebra.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η))) (Real.sqrt GeneratedFunctionAlgebra.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) h_le_7173 hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact weighted_prime_interval_estimate (galois_prime_weight L) h_loc_20222 K₀ C hCK h_cont_47 (Real.log_nonneg h_loc_23513) h_loc_18130 int_109 (GeneratedFunctionAlgebra.ControlledFiberMap b)
        (generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound (Real.log R.q₀) GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b)) h0 hn hs hst hj (degree_comparison_nonneg hn) (degree_comparison_le h0)
        (fun τ u hu => degree_comparison_eq_zero h_cont_47 τ hu) (fun τ => reduction_step_compatible_1 h_cont_47 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact integral_admissible_profile_bound h_cont_47 (Real.log_nonneg h_loc_23513) h_loc_18130.le h0 hn hs hst hj)
    (fun b => IntegralGaloisExtension.galois_prime_weight_estimate R _ _)
    (fun p _ b => by
      have h := BlowupSequenceOpenCover.paired_coordinate_error_bound_1 (exists_chain_preimage p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, R.S k.1) = R.galois_basis_weight b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact IntegralGaloisExtension.galois_section_estimate R h_loc_23513 b τ u
      have hfb : (fun τ j => ∑ k : {k : R.FinitePadicDifferentialData // R.differential_coordinate_index k = b}, (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k.1) τ j) =
          R.local_polynomial_bounds p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.differential_coordinate_index k = b) (fun k => by simp)
          (fun k => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    nonvanishing_on_closed_ball_of_frequently (R.log_modulus_lower_bound hlo) exh_100 hce hfe hsq
  exact key

open Classical in
theorem ArithmeticEstimateData.minor_weight_estimate {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (hI : GeneratedFunctionAlgebra.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, shifted_function_average (galois_prime_weight L) K₀ (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) ≤
      GeneratedFunctionAlgebra.D / (GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x) - Real.log GeneratedFunctionAlgebra.q * ∑ b, interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) +
        ∑ b, (interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) *
            paired_integrals_eq_diagonal (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log GeneratedFunctionAlgebra.x ^ 2 * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b)) +
        C * ∑ ν, (GeneratedFunctionAlgebra.num ν : ℝ) ^ 2 * Real.exp (-((GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η)) + GeneratedFunctionAlgebra.I / Real.sqrt GeneratedFunctionAlgebra.x := by
  have hN : GeneratedFunctionAlgebra.N = 0 := by
    by_contra h
    have := (GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin GeneratedFunctionAlgebra.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin GeneratedFunctionAlgebra.N) := by rw [hN]; infer_instance
  have hD := IntegralGaloisExtension.degree_nonneg_of_rank_zero hN
  have hT : (1 : ℝ) ≤ GeneratedFunctionAlgebra.sc.T := by linarith [GeneratedFunctionAlgebra.sc.hundred_le_thirtieth_power]
  have hh : (1 : ℝ) ≤ GeneratedFunctionAlgebra.h := le_trans (one_le_pow₀ hT) GeneratedFunctionAlgebra.exists_normal_closure_valuations.scale_pow_le_2
  have hx : 0 < GeneratedFunctionAlgebra.x := by
    have h1 := GeneratedFunctionAlgebra.sc.one_le_parameter
    rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end ExtendedRiemannHypothesis_1
