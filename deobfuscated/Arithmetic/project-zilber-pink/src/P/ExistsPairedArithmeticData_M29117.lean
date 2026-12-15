module
public import P.RelativeDifferentialPointData_M26888
public import P.ExtendCoordinateFamily_M91243
public import P.SquareCornerBounds_M37104
public import P.GaloisNumberFieldCondition_M71675
public import P.ArithmeticMeasureData_M68006
public import P.PadicCoordinateEstimate_M02702
public import P.IndependentSumMatrixEstimate_M26059
public import P.LogarithmicExpressionLe_M30602
public import P.WeightedMatrixConditionFinsetSum_M21887
public import P.LogOneAddLeSq_M73699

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

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} in
theorem ArithmeticMeasureData.exists_paired_arithmetic_data (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)
    (exists_uniform_galois_threshold : ∀ q, 2 * ultrascale_ball_index sc g ≤ q →
      (w.res p).valuation_neighborhood_condition has_normalized_inverse_data.E.cur.D.exi_107 OnePoint.infty q ≤ has_normalized_inverse_data.E.measure_scale_4 (6 * has_normalized_inverse_data.E.residue_measure_scale * √sc.T)) :
    ∃ S : PairedArithmeticData w sc g c (FiniteSystemHypotheses x y) (ultrafilter_pair_space w Alg_100 x y) (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) has_normalized_inverse_data.C p,
      S.D = has_normalized_inverse_data.D ∧ S.E = has_normalized_inverse_data.E ∧ S.measure_eq_2 = measure_eq_2 ∧ S.xs = has_normalized_inverse_data.exists_real_separating_element ∧ S.us = has_normalized_inverse_data.common_quadratic_bound ∧ S.u' = has_normalized_inverse_data.u' := by
  obtain ⟨B, is_degree_bound, ternary_matrix, hB, hBX, scale_eq, first_parameter, negY, second_parameter, third_parameter, measure_parameter_eq, parameter_eq_3, scale_eq_2⟩ := has_normalized_inverse_data.exists_compatible_eighth_power_lifts
  obtain ⟨-, h_arg_11696, hXD, h_arg_148, -, h_loc_5800, -, -⟩ := has_normalized_inverse_data.hD
  obtain ⟨-, -, hXE, h_arg_12732, -, hYE, -, -⟩ := has_normalized_inverse_data.hE
  have hT : (0 : ℝ) < measure_eq_2 := lt_of_lt_of_le (by norm_num) K.hundred_le_parameter
  refine ⟨{
      D := has_normalized_inverse_data.D
      E := has_normalized_inverse_data.E
      X_eq := hXE.trans hXD.symm
      matrix_eq_period_product := hYE.trans h_loc_5800.symm
      initial_scale_eq := h_arg_12732.trans h_arg_148.symm
      measure_identity_1 := has_normalized_inverse_data.measure_identity_1
      arithmetic_measure_identity := has_normalized_inverse_data.arithmetic_measure_identity
      coefficient_eq_beta_1 := h_arg_11696
      measure_eq_2 := measure_eq_2
      hundred_le_parameter := K.hundred_le_parameter
      T_eq := K.T_eq
      B := B
      hB := hB
      is_degree_bound := is_degree_bound
      hBX := hBX
      ternary_matrix := ternary_matrix
      scale_eq := scale_eq
      xs := has_normalized_inverse_data.exists_real_separating_element
      square_corner_bounds := has_normalized_inverse_data.upper_left_square_corner_bounds
      us := has_normalized_inverse_data.common_quadratic_bound
      square_corner_bounds_1 := has_normalized_inverse_data.action_quadratic_bound
      u' := has_normalized_inverse_data.u'
      field_condition_at := has_normalized_inverse_data.normalized_inverse_field_condition
      residue_test_eq_base := has_normalized_inverse_data.residue_test_eq_base
      residue_test_eq_base_1 := has_normalized_inverse_data.residue_test_eq_base_1
      independent_sum_matrix_estimate := has_normalized_inverse_data.independent_sum_matrix_estimate
      residue_value_sq_le := has_normalized_inverse_data.residue_value_sq_le
      residue_sq_le_sixth_pow := has_normalized_inverse_data.residue_sq_le_sixth_pow
      residue_size_sq_le_sixth_pow := has_normalized_inverse_data.residue_size_sq_le_sixth_pow
      uniform_polynomial_criterion_bind := measure_eq_2 ^ (-145 : ℤ)
      scale_pos_3 := by positivity
      self_le := le_rfl
      residue_sq_sub_sq_abs_le := has_normalized_inverse_data.residue_sq_sub_sq_abs_le
      logarithmic_expression_le := has_normalized_inverse_data.logarithmic_expression_le
      pow_le_of_scaled_bound := has_normalized_inverse_data.pow_le_of_scaled_bound
      residue_pairing_x_le := has_normalized_inverse_data.residue_pairing_x_le
      residue_pairing_y_le := has_normalized_inverse_data.residue_pairing_y_le
      first_parameter := first_parameter
      negY := negY
      second_parameter := second_parameter
      third_parameter := third_parameter
      measure_parameter_eq := measure_parameter_eq
      parameter_eq_3 := parameter_eq_3
      scale_eq_2 := scale_eq_2
      normalized_inverse_measure_le := has_normalized_inverse_data.normalized_inverse_measure_le
      fiber_x_sq_le := has_normalized_inverse_data.fiber_x_sq_le
      fiber_y_sq_le := has_normalized_inverse_data.fiber_y_sq_le
      exists_uniform_galois_threshold := exists_uniform_galois_threshold }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exists_large_valuation_threshold (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_loc_10103 : K.galois_profile_condition Alg_100 a, (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * measure_eq_2 ^ 2 →
      K.RelativeDifferentialPointData (Alg_100 x) → K.RelativeDifferentialPointData (Alg_100 y) → (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.RelativeDifferentialPointData (Alg_100 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      galois_interval_comparison (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * padic_place_weight p →
      hi * padic_place_weight p ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_arg_11094 : Type) (_ : Fintype h_arg_11094) (_ : DecidableEq h_arg_11094)
      (h_arg_10458 : Type) (_ : Fintype h_arg_10458) (_ : DecidableEq h_arg_10458) (N : ℕ) (_ : NeZero N) (h_loc_18711 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_loc_18711 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N h_loc_18711 C p),
      S.measure_eq_2 = measure_eq_2 ∧ Fintype.card C = (place_index p) ^ polynomial_size_2 p ∧
      S.Φ S.D.c₀ = w.map_105 p (Λ.field_range_le_of_ratios_generate X) ∧
      S.u S.D.c₀ = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 (pos α))
        fun α => X (pos α)) ∧
      w.map_105 p S.u' = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α))
        (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.integer_index_set.τ = σ ∧ S.E.integer_index_set.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.integer_index_set.fin_100 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := valuation_ball_estimate hH
  obtain ⟨c₂, -, hO⟩ := ArithmeticMeasureData.exists_uniform_galois_threshold hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ hlo h_loc_12016 hhi
    h_le_2334 h_loc_1176 hQ pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_mem_156 h_ne_79 h1 h2 h3
  have I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_le_5231, h_loc_10103, hcard, hX, exists_ad_nilpotent_eigenvector_of_row_pairings, hxy, hσ, hlo, h_loc_12016, hhi, h_le_2334, h_loc_1176, hQ, hpos, h_le_8100, hα₀, hy, h_mem_156⟩
  obtain ⟨has_normalized_inverse_data, h_le_7121, h_le_828, h_loc_21110, h_loc_17977⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_ne_79 h1 h2 h3
  obtain ⟨S, h_loc_22387, hSE, hST, h_arg_110, h_arg_9988, h_arg_6760⟩ := has_normalized_inverse_data.exists_paired_arithmetic_data
    (hO c (le_of_max_le_right hc) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I _ has_normalized_inverse_data)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, has_normalized_inverse_data.C, inferInstance, inferInstance, S, hST, has_normalized_inverse_data.parameter_bound_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [PairedArithmeticData.Φ, h_arg_110, h_loc_22387, has_normalized_inverse_data.separator_eq_range]
  · simp only [PairedArithmeticData.u, h_arg_9988, h_loc_22387, has_normalized_inverse_data.small_range_comp]
  · rw [h_arg_6760, has_normalized_inverse_data.small_range_update]
  · rw [h_loc_22387]; exact has_normalized_inverse_data.hD.1
  · rw [hSE]; exact has_normalized_inverse_data.hE.1
  · rw [h_loc_22387]; exact h_le_7121
  · rw [h_loc_22387]; exact h_le_828
  · rw [hSE]; exact has_normalized_inverse_data.hE.2.1
  · rw [hSE]; exact h_loc_21110
  · rw [hSE]; exact h_loc_17977

theorem exists_large_ball_threshold (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_loc_10103 : K.galois_profile_condition Alg_100 a, (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * measure_eq_2 ^ 2 →
      K.RelativeDifferentialPointData (Alg_100 x) → K.RelativeDifferentialPointData (Alg_100 y) → (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.RelativeDifferentialPointData (Alg_100 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      galois_interval_comparison (g := g) a x y 1 lo hi → lo ≤ lo' → padic_place_weight p * hi ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * padic_place_weight p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_arg_11094 : Type) (_ : Fintype h_arg_11094) (_ : DecidableEq h_arg_11094)
      (h_arg_10458 : Type) (_ : Fintype h_arg_10458) (_ : DecidableEq h_arg_10458) (N : ℕ) (_ : NeZero N) (h_loc_18711 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_loc_18711 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N h_loc_18711 C p),
      S.measure_eq_2 = measure_eq_2 ∧ Fintype.card C = (place_index p) ^ polynomial_size_2 p ∧
      S.Φ S.D.c₀ = w.map_105 p (Λ.field_range_le_of_ratios_generate X) ∧
      S.u S.D.c₀ = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 (pos α))
        fun α => X (pos α)) ∧
      w.map_105 p S.u' = w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α))
        (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.integer_index_set.τ = 1 ∧ S.E.integer_index_set.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.integer_index_set.fin_100 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.integer_index_set.τ • a) ^ ((p.1.P : ℕ) ^ (polynomial_size_2 p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := valuation_ball_lift hH
  obtain ⟨c₂, -, hO⟩ := ArithmeticMeasureData.exists_uniform_galois_threshold hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ hlo h_loc_12016 hhi
    h_le_2334 h_loc_1176 hQ pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_mem_156 h_ne_79 h1 h2 h3
  have I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_le_5231, h_loc_10103, hcard, hX, exists_ad_nilpotent_eigenvector_of_row_pairings, hxy, hσ, hlo, h_loc_12016, hhi, h_le_2334, h_loc_1176, hQ, hpos, h_le_8100, hα₀, hy, h_mem_156⟩
  obtain ⟨has_normalized_inverse_data, h_le_7121, h_le_828, h_loc_21110, h_loc_17977⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_ne_79 h1 h2 h3
  obtain ⟨S, h_loc_22387, hSE, hST, h_arg_110, h_arg_9988, h_arg_6760⟩ := has_normalized_inverse_data.exists_paired_arithmetic_data
    (hO c (le_of_max_le_right hc) cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I _ has_normalized_inverse_data)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, has_normalized_inverse_data.C, inferInstance, inferInstance, S, hST, has_normalized_inverse_data.parameter_bound_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [PairedArithmeticData.Φ, h_arg_110, h_loc_22387, has_normalized_inverse_data.separator_eq_range]
  · simp only [PairedArithmeticData.u, h_arg_9988, h_loc_22387, has_normalized_inverse_data.small_range_comp]
  · rw [h_arg_6760, has_normalized_inverse_data.small_range_update]
  · rw [h_loc_22387]; exact has_normalized_inverse_data.hD.1
  · rw [hSE]; exact has_normalized_inverse_data.hE.1
  · rw [h_loc_22387]; exact h_le_7121
  · rw [h_loc_22387]; exact h_le_828
  · rw [hSE]; exact has_normalized_inverse_data.hE.2.1
  · rw [hSE]; exact h_loc_21110
  · rw [hSE]; exact h_loc_17977
  · intro b
    rw [hSE, has_normalized_inverse_data.hE.1]
    exact (frobenius_inverse_pow p K.frob b).symm

end com_125.Field.Quantitative_1.subspace_bound_condition
