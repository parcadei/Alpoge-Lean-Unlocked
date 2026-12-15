module
public import P.CardPolynomialFamilyLe_M32935
public import P.LogHeightLeRankMulLog_M51417
public import P.FractionFieldImageMono_M61967
public import P.DetRowPermNeZero_M09297
public import P.CoeAevalIntermediateField_M74870
public import P.ThreeMulLeTwoPow_M27599
public import P.FractionFieldImageMono_M92046
public import P.FractionFieldImageMono_M10025
public import P.CoefficientHeightMonomialLe_M81379
public import P.ExistsBoundedCounterexampleCondition_M40339
public import P.IntegralPolynomialModel_M14158
public import P.LocalTaylorCongruence_M54134
public import P.IntegralExtensionReductionHolds_M09593
public import P.NormCoeffProdSubLe_M13555
public import P.IntermediateFieldIntegrality_M50752
public import P.IntermediateIntegralityConditionHolds_M27869
public import P.PointConditionRenameInr_M86230
public import P.NumberFieldGeometricProperty_M29582
public import P.PolynomialSubfieldCriterion_M40929
public import P.IntermediateFieldGaloisCondition_M74811
public import P.FiniteMatrixCriterion_M54343
public import P.MatrixFieldCondition_M50378
public import P.MatrixFieldCriterion_M65614
public import P.NatPowLePowOfLe_M39201
public import P.MapCoordinateTriple_M40054
public import P.RationalShadowEstimate_M72507

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def UniformSectionFrameBounds (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def logarithmic_cutoff : ℕ → ℕ := integral_coordinate_bound_2 IntegralSubfields.integral_degree_bound valuation_exponent_bound

def combined_coordinate_bound (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + nested_growth_majorant coords b + logarithmic_cutoff b + RangeBounds.growth_composition_bound IntegralSubfields.integral_degree_bound logarithmic_cutoff b

def symplectic_reduction_bound (exists_supported_symplectic_reduction height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (exists_supported_symplectic_reduction i + number_field_integrality_bound i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem integral_extension_log_bound : integral_extension_condition_8 := integral_extension_reduction_holds integral_polynomial_model

theorem integral_extension_condition_holds_4 : integral_extension_condition_61 := integral_polynomial_model_condition_1 integral_extension_condition_holds_2 integral_extension_log_bound

theorem integral_subfield_complexity_bound : integral_complexity_bound IntegralSubfields.integral_degree_bound := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨IntegralSubfields.fraction_field_image_inv hX hf, fun i => ?_⟩, fun v wed_100 => ?_, fun ι _ v P hι wed_100 hP => ?_⟩
  · exact FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX
      (IntegralSubfields.coordinate_derivation_bound_1 integral_extension_condition_holds_2 polynomial_growth_principle_1 integral_extension_condition_holds_4 intermediate_integrality_condition_holds hX 𝒟 i hs hK hf)
      (by unfold IntegralSubfields.integral_degree_bound; omega)
  · exact FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX
      (IntegralSubfields.integral_specialization_bound integral_extension_condition_holds_2 polynomial_growth_principle_1 integral_extension_condition_holds_4 intermediate_integrality_condition_holds hX 𝒟 hs hK v wed_100)
      (by unfold IntegralSubfields.integral_degree_bound; omega)
  · exact FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX (IntegralSubfields.fraction_field_image_aeval integral_extension_condition_holds_2 hX v P hι wed_100 hP)
      (by unfold IntegralSubfields.integral_degree_bound; omega)

theorem valuation_exponent_bound_spec : tensor_density_laurent_representation_bound valuation_exponent_bound := fun d b =>
  ⟨density_operator_polynomial b, density_operator_polynomial b ^ d.factorial, density_poly_field_condition b, density_poly_pow_field_condition b, fun K _ ζ x =>
    ⟨eval_adapted_coordinates ζ x b, by rw [map_pow, eval_adapted_coordinates]; rfl⟩⟩

theorem uniform_section_frame_bounds : UniformSectionFrameBounds logarithmic_cutoff presentation_transform_complexity_bounds := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone valuation_exponent_bound := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := arithmetic_specialization_bound_1 integral_extension_condition_holds_2 intermediate_field_integrality_19 integral_subfield_complexity_bound valuation_exponent_bound_spec mono
    𝔽 hX hb₀ hs hd a
  exact ⟨FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX (fraction_field_image_closed hX h₂) (hG b),
    FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX (fraction_field_image_closed hX h₁) (hG b)⟩

theorem integral_subfield_bound : UniformSectionFrameBounds (RangeBounds.growth_composition_bound IntegralSubfields.integral_degree_bound logarithmic_cutoff) theta_products_nonzero_and_fraction_field_image := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := RangeBounds.frame_integrality_estimate polynomial_growth_principle_1 integral_extension_condition_holds_2 integral_subfield_complexity_bound
    (uniform_section_frame_bounds _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, FactorialBounds.fraction_field_image_mono integral_extension_condition_holds_2 hX h₁ (hG b)⟩

theorem uniform_galois_bounds_of_coordinates {field exchange coords : ℕ → ℕ} (hF : UniformSectionFrameBounds field is_field_bound)
    (hE : UniformSectionFrameBounds exchange fraction_field_image_integral_growth_condition) (hC : integral_growth_condition coords) :
    UniformSectionFrameBounds (iteration_cutoff (combined_coordinate_bound field exchange coords)) growth_majorant_condition := fun _ hG =>
  bound_transfer_of_majorant integral_extension_condition_holds_2 polynomial_growth_principle_1 (hF _ fun b => by unfold combined_coordinate_bound; omega) intermediate_field_integrality_19
    (filtered_unit_family_of_integrality _ intermediate_integrality_condition_holds (hE _ fun b => by unfold combined_coordinate_bound; omega))
    (minpoly_bound_of_majorant integral_extension_condition_holds_2 local_taylor_congruence_1 integral_extension_log_bound integral_extension_condition_holds_4 hC fun b => by unfold combined_coordinate_bound; omega)
    (uniform_section_frame_bounds _ fun b => by unfold combined_coordinate_bound; omega)
    (integral_subfield_bound _ fun b => by unfold combined_coordinate_bound; omega) finite_coordinate_condition (number_field_geometric_property intermediate_field_galois_condition)
    (polynomial_subfield_criterion_1 intermediate_integrality_condition_holds finite_matrix_criterion_3 matrix_field_condition_2 matrix_field_criterion_1) hG

theorem uniform_section_frame_bounds_1 : UniformSectionFrameBounds number_field_integrality_bound growth_function_condition_1 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (height_lt_log_bound X b d F x₀ hd hX hb S).trans_le ?_
  have exh_100 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) exh_100

theorem abc_of_uniform_bounds {exists_integral_lift_of_integer exists_supported_symplectic_reduction height data : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hV : effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison)
    (hD : UniformSectionFrameBounds exists_supported_symplectic_reduction is_number_ring_bound) (hH : UniformSectionFrameBounds height prime_ideal_growth_condition) (hA : UniformSectionFrameBounds data growth_majorant_condition) (hP : complement_jacobian_log_estimate)
    (d n : ℕ) :
    AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (iterated_degree_bound_2 (symplectic_reduction_bound exists_supported_symplectic_reduction height data fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b))
      (fun b m => 2 * comparison_size_bound diagonal_growth_bound_2 intertwining_operator_comparison b m) d n) := by
  have hle : ∀ b, exists_supported_symplectic_reduction b + number_field_integrality_bound b + height b + data b + exists_integral_lift_of_integer (diagonal_growth_bound_2 b) + 100 * (b + 1) ^ 5 ≤
      symplectic_reduction_bound exists_supported_symplectic_reduction height data (fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b)) b := fun b =>
    Finset.single_le_sum (f := fun i => exists_supported_symplectic_reduction i + number_field_integrality_bound i + height i + data i + exists_integral_lift_of_integer (diagonal_growth_bound_2 i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (symplectic_reduction_bound exists_supported_symplectic_reduction height data fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, exists_supported_symplectic_reduction b + number_field_integrality_bound b + height b + data b + exists_integral_lift_of_integer (diagonal_growth_bound_2 b) ≤
      symplectic_reduction_bound exists_supported_symplectic_reduction height data (fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact growth_bound_comparison hV diagonal_growth_estimate uniform_growth_bound_2 hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (uniform_section_frame_bounds_1 _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP number_field_automorphism_estimate dedekind_norm_condition_holds_2 d n

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
