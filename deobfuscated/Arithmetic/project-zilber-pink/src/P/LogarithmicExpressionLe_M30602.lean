module
public import P.ArithmeticMeasureData_M68006
public import P.IndependentSumMatrixEstimate_M26059
public import P.ScaledBallWeightBinary_M55108
public import P.ScaledBallWeightIntegralLe_M80824
public import P.NormalizedInverseConstantEq_M05650
public import P.WeightedMatrixConditionFinsetSum_M63018

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasure_4

theorem weight_integral_extend_1 (sc : RationalUltrascale) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition) γ = weight_family_integral sc.n (Function.extend pos translation_domain_condition 0 γ) := by
  unfold FlatUltrafilterModel.ultrascale_orbit_weight
  rw [Finset.sum_eq_single σ]
  · simp [FlatUltrafilterModel.galois_reindex_weights]
  · intro τ' _ h
    simp [FlatUltrafilterModel.galois_reindex_weights, h, weight_family_integral]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem weight_integral_zero (n : ℕ) : weight_family_integral n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [weight_family_integral]

theorem galois_reindex_pairing (sc : RationalUltrascale) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition) γ = ∑ α, weight_family_integral sc.n (translation_domain_condition α) := by
  simp only [weight_integral_extend_1]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      weight_family_integral sc.n (Function.extend pos translation_domain_condition 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact weight_integral_zero sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem scaled_ball_weight_dichotomy {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : FiniteSetWithZeroAndFinset) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    FlatUltrafilterModel.galois_reindex_weights pos σ (fun α => scaled_ball_weight g (iA α) Q) i m μ = 0 ∨
      FlatUltrafilterModel.galois_reindex_weights pos σ (fun α => scaled_ball_weight g (iA α) Q) i m μ = 1 := by
  unfold FlatUltrafilterModel.galois_reindex_weights
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact scaled_ball_weight_binary g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem injective_update_of_not_mem_range {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem valuation_derivation_change_le {measure_eq_2 T N : ℝ} (hT : T = measure_eq_2 ^ 30) (h_loc_3358 : 100 ≤ measure_eq_2) (hN : N ≤ measure_eq_2 ^ 4) :
    N * (T ^ 5)⁻¹ ≤ measure_eq_2 ^ (-146 : ℤ) := by
  have h0 : 0 < measure_eq_2 := by linarith
  subst hT
  have e : measure_eq_2 ^ (-146 : ℤ) = measure_eq_2 ^ 4 * ((measure_eq_2 ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {measure_eq_2 : ℝ} (h_loc_3358 : 100 ≤ measure_eq_2) :
    0 ≤ measure_eq_2 ^ (-146 : ℤ) ∧ 2 * measure_eq_2 ^ (-146 : ℤ) ≤ measure_eq_2 ^ (-145 : ℤ) ∧ measure_eq_2 ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < measure_eq_2 := by linarith
  have hp : 0 < measure_eq_2 ^ (-146 : ℤ) := zpow_pos h0 _
  have e : measure_eq_2 ^ (-145 : ℤ) = measure_eq_2 * measure_eq_2 ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem sq_add_one_le_sixth_pow {measure_eq_2 : ℝ} (h_loc_3358 : 100 ≤ measure_eq_2) : measure_eq_2 ^ 2 + 1 ≤ measure_eq_2 ^ 6 := by
  have a2 : 1 ≤ measure_eq_2 ^ 2 := by nlinarith
  have a3 : measure_eq_2 ^ 6 = measure_eq_2 ^ 2 * measure_eq_2 ^ 4 := by ring
  have le_one_sub_inv_mul : 2 ≤ measure_eq_2 ^ 4 := by nlinarith
  nlinarith

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem sum_model_weight_integral_le : ∑ α, weight_family_integral sc.n (model_weight_family K α) ≤ measure_eq_2 ^ 2 := by
  calc ∑ α, weight_family_integral sc.n (model_weight_family K α) ≤ ∑ _α : κ, measure_eq_2 := Finset.sum_le_sum fun α _ => scaled_ball_weight_integral_le K α
    _ = Fintype.card κ * measure_eq_2 := by simp
    _ ≤ measure_eq_2 * measure_eq_2 := mul_le_mul_of_nonneg_right K.card (by linarith [K.hundred_le_parameter])
    _ = measure_eq_2 ^ 2 := by ring

theorem abs_integral_test_le {pos' : κ → ν} (Λ' : w.Inv_100 sc ν Alg_100 (FlatUltrafilterModel.galois_reindex_weights pos' σ (model_weight_family K)) (sc.T ^ 5)⁻¹)
    (h_lt_1150 : Function.Injective pos') (hX : siegel_uniformization_1 fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4) :
    |isi_100 (Λ'.field_range_le_of_ratios_generate X) ^ 2 - ∑ α, weight_family_integral sc.n (model_weight_family K α)| ≤ measure_eq_2 ^ (-146 : ℤ) := by
  have h := Λ'.invariant_family_single_automorphism σ (fun γ τ' h => by simp [FlatUltrafilterModel.galois_reindex_weights, h])
    (fun γ m μ => scaled_ball_weight_dichotomy h_lt_1150 σ g K.iA (padic_place_weight p) (γ, σ) m μ) hX
  rw [galois_reindex_pairing sc h_lt_1150] at h
  exact h.trans (valuation_derivation_change_le K.T_eq K.hundred_le_parameter hc)

theorem measure_constant_eq_weight_integral : has_normalized_inverse_data.E.mem_span_variables_of_constant_coeff_zero + has_normalized_inverse_data.E.measure_normalization_constant = ∑ α, weight_family_integral sc.n (model_weight_family K α) ∧ has_normalized_inverse_data.E.measure_normalization_constant = 0 ∧
    has_normalized_inverse_data.E.measure_constant_1 = weight_family_integral sc.n (model_weight_family K α₀) := by
  have hx := NumberFieldDistribution_2.weight_integral_none has_normalized_inverse_data.hE
  have hy := NumberFieldDistribution_2.orbit_weight_eq_right has_normalized_inverse_data.hE
  have hr := NumberFieldDistribution_2.orbit_weight_sum_erase_pair has_normalized_inverse_data.hE
  have hy0 : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) y = 0 := by
    rw [weight_integral_extend_1, Function.extend_apply' _ _ _ fun h => I.not_mem_range_pos h]
    exact weight_integral_zero sc.n
  have hx0 : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)) x = weight_family_integral sc.n (model_weight_family K α₀) := by
    rw [weight_integral_extend_1, ← I.pos_base_eq, I.indicator_injective_1.extend_apply]
  have hsum := galois_reindex_pairing sc I.indicator_injective_1 σ (model_weight_family K)
  have h1 := Finset.add_sum_erase Finset.univ (FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have h_loc_22842 : has_normalized_inverse_data.E.measure_normalization_constant = 0 := by
    simp only [ResidueMeasureParameters.measure_normalization_constant]
    rw [hy, hy0]
  have h_loc_17144 : has_normalized_inverse_data.E.measure_constant_1 = weight_family_integral sc.n (model_weight_family K α₀) := by
    simp only [ResidueMeasureParameters.measure_constant_1]
    rw [hx, hx0]
  refine ⟨?_, h_loc_22842, h_loc_17144⟩
  simp only [ResidueMeasureParameters.mem_span_variables_of_constant_coeff_zero, ResidueMeasureParameters.measure_constant_1, ResidueMeasureParameters.measure_normalization_constant]
  rw [hx, hr, hy, ← hsum]
  linarith

end GlobalMeasure_4

namespace ArithmeticMeasureData

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem residue_value_sq_le : isi_100 (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) ^ 2 ≤ measure_eq_2 ^ 6 := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, has_normalized_inverse_data.separator_eq_range]
  exact I.dyadic_tail_sum_le_sq

theorem residue_sq_le_sixth_pow : isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) ^ 2 ≤ measure_eq_2 ^ 6 := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, GlobalMeasure_4.normalized_inverse_constant_eq has_normalized_inverse_data]
  have h := (abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.number_field_identity I.indicator_injective_1 I.eventually_norm_sub_fderiv_le_second_variable I.card)).2
  have hS := GlobalMeasure_4.sum_model_weight_integral_le (K := K)
  have hs := GlobalMeasure_4.small K.hundred_le_parameter
  linarith [GlobalMeasure_4.sq_add_one_le_sixth_pow K.hundred_le_parameter]

theorem residue_size_sq_le_sixth_pow : isi_100 (w.map_105 p has_normalized_inverse_data.u') ^ 2 ≤ measure_eq_2 ^ 6 := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2]
  have h := (abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.field_identity_1
    (GlobalMeasure_4.injective_update_of_not_mem_range I.indicator_injective_1 α₀ I.not_mem_range_pos) I.eventually_norm_sub_fderiv_le_second_variable I.card)).2
  have hS := GlobalMeasure_4.sum_model_weight_integral_le (K := K)
  have hs := GlobalMeasure_4.small K.hundred_le_parameter
  have e : has_normalized_inverse_data.u' = has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X := rfl
  rw [e]
  linarith [GlobalMeasure_4.sq_add_one_le_sixth_pow K.hundred_le_parameter]

theorem residue_sq_sub_sq_abs_le :
    |isi_100 (w.map_105 p has_normalized_inverse_data.u') ^ 2 - isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) ^ 2| ≤ measure_eq_2 ^ (-145 : ℤ) := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, (MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, GlobalMeasure_4.normalized_inverse_constant_eq has_normalized_inverse_data]
  have h1 := abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.field_identity_1
    (GlobalMeasure_4.injective_update_of_not_mem_range I.indicator_injective_1 α₀ I.not_mem_range_pos) I.eventually_norm_sub_fderiv_le_second_variable I.card)
  have h2 := abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.number_field_identity I.indicator_injective_1 I.eventually_norm_sub_fderiv_le_second_variable I.card)
  have hs := GlobalMeasure_4.small K.hundred_le_parameter
  have e : has_normalized_inverse_data.u' = has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem logarithmic_expression_le : isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) ^ 2 ≤ has_normalized_inverse_data.E.mem_span_variables_of_constant_coeff_zero + measure_eq_2 ^ (-145 : ℤ) := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, GlobalMeasure_4.normalized_inverse_constant_eq has_normalized_inverse_data]
  have h := (abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.number_field_identity I.indicator_injective_1 I.eventually_norm_sub_fderiv_le_second_variable I.card)).2
  have hm := GlobalMeasure_4.measure_constant_eq_weight_integral has_normalized_inverse_data
  have hs := GlobalMeasure_4.small K.hundred_le_parameter
  linarith [hm.1, hm.2.1]

theorem pow_le_of_scaled_bound : has_normalized_inverse_data.E.mem_span_variables_of_constant_coeff_zero + has_normalized_inverse_data.E.measure_normalization_constant ≤ isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) ^ 2 + measure_eq_2 ^ (-145 : ℤ) := by
  rw [(MaskedCoefficientBounds.residue_map_preserves_invariants w.toMaskedCoefficientBounds p _).2, GlobalMeasure_4.normalized_inverse_constant_eq has_normalized_inverse_data]
  have h := (abs_le.mp (GlobalMeasure_4.abs_integral_test_le has_normalized_inverse_data.number_field_identity I.indicator_injective_1 I.eventually_norm_sub_fderiv_le_second_variable I.card)).1
  have hm := GlobalMeasure_4.measure_constant_eq_weight_integral has_normalized_inverse_data
  have hs := GlobalMeasure_4.small K.hundred_le_parameter
  linarith [hm.1]

theorem residue_pairing_x_le : matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.integer_index_set.X) ≤ has_normalized_inverse_data.D.measure_constant_1 + measure_eq_2 ^ (-145 : ℤ) :=
  GlobalMeasure_4.left_measure_le_add_error has_normalized_inverse_data

theorem residue_pairing_y_le : matrix_family_bilinear_form (w.map_105 p has_normalized_inverse_data.u') (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.Y) ≤ has_normalized_inverse_data.E.measure_constant_1 + measure_eq_2 ^ (-145 : ℤ) :=
  GlobalMeasure_4.right_measure_le_add_error has_normalized_inverse_data

theorem normalized_inverse_measure_le : has_normalized_inverse_data.E.measure_constant_1 ≤ measure_eq_2 := by
  rw [(GlobalMeasure_4.measure_constant_eq_weight_integral has_normalized_inverse_data).2.2]
  exact GlobalMeasure_4.scaled_ball_weight_integral_le K α₀

theorem fiber_x_sq_le : isi_100 (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.integer_index_set.X) ^ 2 ≤ measure_eq_2 := by
  have hX : siegel_uniformization_1 (X x) := (joint_iff_marginals_and_independence.mp I.eventually_norm_sub_fderiv_le_second_variable).1 x
  show isi_100 (witt_lift_matrix_condition (w.A.res p.1.P) has_normalized_inverse_data.D.integer_index_set.X) ^ 2 ≤ measure_eq_2
  rw [has_normalized_inverse_data.hD.2.2.1, local_value_sq_eq hX.1, hX.H]
  simp only [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.differential_point_data.2.2.2

theorem fiber_y_sq_le : isi_100 (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.Y) ^ 2 ≤ measure_eq_2 := by
  have hY : siegel_uniformization_1 (X y) := (joint_iff_marginals_and_independence.mp I.eventually_norm_sub_fderiv_le_second_variable).1 y
  show isi_100 (witt_lift_matrix_condition (w.A.res p.1.P) (has_normalized_inverse_data.D.integer_index_set.U (.inr ()))) ^ 2 ≤ measure_eq_2
  rw [has_normalized_inverse_data.hD.2.2.2.2.2.1]
  show isi_100 (witt_lift_matrix_condition (w.A.res p.1.P) (X y)) ^ 2 ≤ measure_eq_2
  rw [local_value_sq_eq hY.1, hY.H]
  simp only [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.differential_point.2.2.2

end ArithmeticMeasureData

end com_125.Field.Quantitative_1.subspace_bound_condition
