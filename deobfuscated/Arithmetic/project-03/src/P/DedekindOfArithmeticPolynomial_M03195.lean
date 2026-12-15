import P.PolynomialDimensionBoundPos_M05114
import P.ArithmeticBoundOfEven_M76969
import P.PolynomialEstimateOfIntegralCondition_M47852
import P.ExistsHomogeneousExtension_M67474
import P.FieldConditionOfIntegralHeightBounds_M25005
import P.StableUnderBaseChangedEndomorphism_M99292
import P.CardComplexEmbeddingsOverBase_M59853
import P.DedekindNumberFieldTheorem_M68756
import P.DedekindLocalConditionHolds_M02187
import P.HeightOnePrimeProperty_M95233
import P.AuxiliaryProperty_M32611
import P.ComplexLevelCoefficient_M43957

namespace w_arith.AbelianHeights_1

open NumberFieldEmbeddings_1

theorem dedekind_of_arithmetic_polynomial (hP : polynomial_condition_over_number_field_1) : dedekind_field_condition_9 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := exists_simultaneous_analytic_bounds g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * polynomial_dimension_bound g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (polynomial_dimension_bound_pos g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, hei_109, exists_weighted_homogeneous_monic_relation, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * polynomial_dimension_bound g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (polynomial_dimension_bound g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, hei_109,
    polynomial_bound_of_dimension_dvd hM ((Dvd.intro_left _ rfl).trans hd), exists_weighted_homogeneous_monic_relation, hsep⟩

theorem dedekind_local_condition_holds_1 : lang_silverman_constant_base_change_le :=
  integrality_of_field_conditions dedekind_number_field_theorem number_field_base_change_1
    number_field_finite_family_1
    (field_condition_of_integral_height_bounds dedekind_local_condition_holds height_one_prime_property_1)

theorem number_field_bound_of_prime_matrix_condition (hP : polynomial_condition_over_number_field_1)
    (hT : number_field_measure_condition) : level_log_height_bound :=
  polynomial_estimate_of_integral_condition (dedekind_of_arithmetic_polynomial hP) (number_field_measure_condition_holds_1 hT)
    dedekind_local_condition_holds_1


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem height_one_estimates (hIn : dedekind_field_condition_9) (h_loc_11407 : exists_ne_zero_theta_value)
    (h_loc_17611 : dedekind_prime_condition_42) (analytic_differentiability_3 : period_neighborhood_integrality_condition)
    (h_arg_14298 : periodic_quotient_locally_square_integrable) (h_loc_12277 : period_neighborhood_dedekind_hypothesis)
    (h_loc_8082 : dedekind_constraint_of_prime_and_specialization) (hGE : number_field_integrality_condition_3) (h_loc_18171 : number_field_integral_extension_condition)
    (h_le_8086 : number_field_ideal_condition) (h_loc_5310 : relative_place_values_lower_bound)
    (h_loc_4066 : base_change_volume_forms_proportional) (h_loc_5137 : relative_place_bound_of_ideal_estimates) (h_loc_10555 : le_local_height_of_le_relative_values)
    (h_loc_7543 : height_one_factorization_condition) (h_mem_2328 : twisted_period_eval_on_scalars) (h_loc_2448 : archimedean_log_bound_of_det_bound)
    (h_loc_2605 : dedekind_field_condition_2) (h_loc_18719 : period_compatible_compositum_condition) (h_le_1965 : dedekind_integrality_condition_23)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), polynomial_dimension_bound g ∣ M → uniform_model_condition g M hM)
    (hBC : lang_silverman_constant_base_change_le) : level_log_height_bound := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := arithmetic_field_reduction hIn h_loc_11407 h_loc_17611 (h_loc_12277 analytic_differentiability_3 h_arg_14298) h_loc_8082 hGE h_loc_18171
    h_le_8086 h_loc_5310 h_loc_4066 h_loc_5137 h_loc_10555 h_loc_7543 h_mem_2328 h_loc_2448 g
  refine ⟨M₁ * polynomial_dimension_bound g, Nat.mul_pos hM₁ (polynomial_dimension_bound_pos g), fun M hM h_loc_24136 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans h_loc_24136
  have hrel : polynomial_dimension_bound g ∣ M := (dvd_mul_left _ _).trans h_loc_24136
  obtain ⟨N, b, N₁, hN, hb, h_loc_22160, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ h_loc_20176 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, szp_100⟩ := h_loc_22160 τ hτ L i y hy hζ h_loc_20176
  have hclosed : ∀ k : evaluation_field hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (evaluation_field hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy h_loc_20176 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_7006, h_loc_1959, hcomp⟩ := h_loc_18719 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_loc_20176 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (evaluation_field hM ρ) (evaluation_field hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : embedded_coordinate_condition i₁ (theta_value_at_level M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, h_loc_1904⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_loc_1959 F₁ ρ₁ h_le_7006 (szp_100 F₁ ρ₁ h_le_7006) m' hm'
  have key := h_loc_2605 g L₁ _ m' (Der_100 g M) _ a N b hy0 ha hN hb hfin h_loc_1904
  rw [h_le_1965 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have h_loc_3154 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply ereal_le_of_pos_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [h_loc_3154]
  ring

theorem polynomial_estimate_of_height_bounds (hIn : dedekind_field_condition_9)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), polynomial_dimension_bound g ∣ M → uniform_model_condition g M hM)
    (hBC : lang_silverman_constant_base_change_le) : level_log_height_bound :=
  height_one_estimates hIn continuous_matrix_spec number_field_polynomial_property_holds
    meromorphic_differential_estimate differential_polynomial_theorem
    continuous_differential_transfer measure_field_extension_theorem
    number_field_integrality_condition_holds_3 height_one_place_bound_3
    (valuation_extension_of_local_conditions intermediate_valuation_extension valuation_extension_condition_verified
      valuation_extension_condition_holds_20 valuation_extension_property_holds_4
      intermediate_field_valuation_condition_holds_7 valuation_intermediate_field_theorem
      valuation_tower_compatibility_1 valuation_transfer_condition_holds
      valuation_extension_condition_valid valuation_center_property valuation_subring_extension
      arithmetic_trace_condition_holds)
    number_field_ideal_estimate_holds number_field_algebra_property number_field_dedekind_estimate
    height_condition_dedekind number_field_polynomial_theorem_3 analytic_polynomial_theorem
    complex_matrix_identity lang_silverman_constant_le_log_height_bound dedekind_arithmetic_condition_holds_7
    finite_number_field_family_theorem hAlg hBC

theorem polynomial_estimate_of_arithmetic_condition (hP : polynomial_condition_over_number_field_1)
    (hAC : auxiliary_property_1) : level_log_height_bound :=
  polynomial_estimate_of_height_bounds (dedekind_of_arithmetic_polynomial hP)
    (fun g M hM hd => hAC g M hM (polynomial_bound_of_dimension_dvd hM hd)) dedekind_local_condition_holds_1

end w_arith.AbelianHeights_1
