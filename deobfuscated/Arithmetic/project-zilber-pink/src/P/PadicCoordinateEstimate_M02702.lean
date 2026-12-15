module
public import P.ArithmeticMeasureData_M68006
public import P.ExtendCoordinateFamily_M91243
public import P.OneLeBetaMulScale_M94233
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.ResidueFieldCardPow_M09614
public import P.LogarithmicParameterBound_M85450
public import P.BallPairWeightIsBallBound_M70089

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

namespace ArithmeticMeasures_2

theorem padic_coordinate_estimate (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi')
      (h_arg_11765 : L ≃ₐ[ℚ] L), (h_arg_11765 = σ ∨ h_arg_11765 = 1) → galois_interval_comparison (g := g) a x y h_arg_11765 lo hi →
      hi ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 → ∀ h_arg_9599 : ℝ, g.β ≤ h_arg_9599 → h_arg_9599 ≤ lo' → lo ≤ lo' →
      hi' ≤ h_arg_9599 * padic_place_weight p → hi' ≤ hi * padic_place_weight p →
    ∃ has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765, has_normalized_inverse_data.D.lo = lo ∧ has_normalized_inverse_data.D.hi = hi ∧ has_normalized_inverse_data.E.lo = h_arg_9599 ∧ has_normalized_inverse_data.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := finite_index_measure_estimate hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_arg_11765 h_loc_23239 h_ne_79 hD h_arg_9599
    h_arg_14352 h_arg_9991 hlo number_field_polynomial_4 double_block_equiv_1
  have nor_101 : 2 ≤ c := by omega
  obtain ⟨hΓ, h_loc_3705, h_loc_21966, h_le_2327⟩ := logarithmic_parameter_bound_1 K
  have h_loc_13560 : (100 : ℝ) ≤ measure_eq_2 := K.hundred_le_parameter
  have h_loc_1092 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_loc_10516 : measure_eq_2 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ h_loc_1092 (by norm_num)
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.beta_condition
  have hle_130 : 0 < lo := lt_of_lt_of_le hβ I.lower_scale_ge
  have h_lt_37 : 0 < h_arg_9599 := lt_of_lt_of_le hβ h_arg_14352
  have h_loc_24569 : sc.T ^ 2 = measure_eq_2 ^ 60 := by rw [K.T_eq, ← pow_mul]
  have h_le_7013 : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * measure_eq_2 ^ 2 := I.exp_factor_le_scale_sq
      _ ≤ g.β * measure_eq_2 ^ 60 := by gcongr <;> first | exact h_loc_1092 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_loc_24569]
  have h_le_5269 : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * padic_place_weight p := double_block_equiv_1
      _ ≤ (g.β * measure_eq_2 ^ 2) * measure_eq_2 := by
          gcongr <;> first | exact I.exp_factor_le_scale_sq | exact h_loc_21966 | linarith [I.lo_le] | linarith
      _ = g.β * measure_eq_2 ^ 3 := by ring
      _ ≤ g.β * measure_eq_2 ^ 60 := by gcongr <;> first | exact h_loc_1092 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_loc_24569]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) polynomial_relation_iff
    linarith
  have h_loc_11447 : (0 : ℝ) ≤ (place_index p : ℝ) ^ polynomial_size_2 p := by positivity
  obtain ⟨C, definable_polynomial_system, bounded_relation_complexity_of_projection, c₀, ul, adjoint_intertwiner_rigidity, hcard, h_le_5228, h_loc_25005, hτ, h_loc_2879⟩ := residue_field_card_pow K
  have h_loc_14222 : (Fintype.card C : ℝ) = (place_index p : ℝ) ^ polynomial_size_2 p := by rw [h_le_5228]; push_cast; rfl
  have h_loc_20575 : (Alg_100 y : ℝ) * sc.T ^ c ≤ Alg_100 x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have h_mem_2083 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ pol_110)
  obtain ⟨integer_index_set, h_loc_22387⟩ := NumberFieldDistribution_2.exists_coordinate_family K (c := c) hcF nor_101 I.ok (by linarith [I.card]) I.eventually_norm_sub_fderiv_le_second_variable I.hxy h_loc_20575 h_arg_11765
    le_rfl h_mem_2083 (galois_interval_comparison_left h_ne_79) (galois_interval_bound h_ne_79 pol_110 I.lower_scale_ge le_rfl (Or.inr rfl)) (galois_interval_comparison_right h_ne_79)
  have h_loc_7107 : integer_index_set.NumberFieldApproximationData lo hi := galois_interval_comparison_estimate h_loc_22387 h_ne_79
  have h_le_2483 : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ hle_130, h_loc_14222]
    calc hi ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 := hD
      _ = (place_index p : ℝ) ^ polynomial_size_2 p * (1 / 2) * lo := by ring
      _ ≤ (place_index p : ℝ) ^ polynomial_size_2 p * (1 - 1 / sc.T) * lo := by gcongr
  have h_loc_1279 : integer_index_set.τ = σ ∨ integer_index_set.τ = 1 := by rw [h_loc_22387.1]; exact h_loc_23239
  obtain ⟨D, h_arg_3412, -, h_le_7121, h_le_828, h_arg_5847, h_arg_4905⟩ := hR c hc w sc g K.log_terms_le_fractional_powers (FiniteSystemHypotheses x y) (ultrafilter_pair_space w Alg_100 x y)
    (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) integer_index_set ∅ (by simp) p lo hi I.lower_scale_ge I.lo_le h_le_7013 h_loc_7107 C h_le_2483 c₀ ul adjoint_intertwiner_rigidity
    hcard h_loc_25005 (hτ _ h_loc_1279).1 (hτ _ h_loc_1279).2 h_loc_2879
  obtain ⟨paired_representation_integral_matrix_condition, hSE, h_arg_6278⟩ := finite_system_unit_bound K hcF nor_101 I hlo
  have h_loc_14020 : paired_representation_integral_matrix_condition.NumberFieldApproximationData h_arg_9599 hi' := fun m μ hm => ⟨le_trans h_arg_9991 (h_arg_6278 m μ hm).1, (h_arg_6278 m μ hm).2⟩
  have h_le_3664 : lo' ≤ hi' := lower_le_upper_1 K I
  have h_le_5809 : hi' / h_arg_9599 ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_lt_37, h_loc_14222]
    calc hi' ≤ h_arg_9599 * padic_place_weight p := number_field_polynomial_4
      _ ≤ h_arg_9599 * ((place_index p : ℝ) ^ polynomial_size_2 p / 2) := by gcongr; linarith
      _ = (place_index p : ℝ) ^ polynomial_size_2 p * (1 / 2) * h_arg_9599 := by ring
      _ ≤ (place_index p : ℝ) ^ polynomial_size_2 p * (1 - 1 / sc.T) * h_arg_9599 := by gcongr
  have h_le_3157 : paired_representation_integral_matrix_condition.τ = σ ∨ paired_representation_integral_matrix_condition.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, h_arg_7946, -, h_loc_21110, h_loc_17977, h_arg_10830, h_loc_11706⟩ := hR c hc w sc g K.log_terms_le_fractional_powers (FiniteSystemHypotheses x y) (ultrafilter_pair_space w Alg_100 x y)
    (mem_of_coordinate_extension w.D (Alg_100 y)) (Alg_100 x) (lattice_pair_height_data Alg_100 x y) paired_representation_integral_matrix_condition ∅ (by simp) p h_arg_9599 hi' h_arg_14352 (le_trans h_arg_9991 h_le_3664) h_le_5269 h_loc_14020 C
    h_le_5809 c₀ ul adjoint_intertwiner_rigidity hcard h_loc_25005 (hτ _ h_le_3157).1 (hτ _ h_le_3157).2 h_loc_2879
  obtain ⟨number_field_identity, exists_ad_nilpotent_eigenvector_of_row_pairings, hz⟩ := K.good ν Alg_100 pos I.indicator_injective_1 (K.small_range_sequence_of_bounds fun α => I.ok.2 (pos α))
  have h_inj_67 : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases wed_100 : v = α₀
    · rw [hu, wed_100]
    · subst hu
      rw [Function.update_self, Function.update_of_ne wed_100] at huv
      exact absurd ⟨v, huv.symm⟩ I.not_mem_range_pos
    · subst wed_100
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.not_mem_range_pos
    · rw [Function.update_of_ne hu, Function.update_of_ne wed_100] at huv
      exact I.indicator_injective_1 huv
  obtain ⟨field_identity_1, h_loc_14615, hz'⟩ := K.good ν Alg_100 (Function.update pos α₀ y) h_inj_67 (K.small_range_sequence_of_bounds fun α => I.ok.2 _)
  let has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765 :=
    { C := C
      parameter_bound_4 := h_le_5228
      D := D
      hD := by rw [h_arg_3412]; exact h_loc_22387
      E := E
      hE := by rw [h_arg_7946]; exact hSE
      arithmetic_measure_identity := by rw [h_arg_10830, h_arg_5847]
      measure_identity_1 := by rw [h_loc_11706, h_arg_4905]
      number_field_identity := number_field_identity
      exists_ad_nilpotent_eigenvector := exists_ad_nilpotent_eigenvector_of_row_pairings
      witness_eq := hz
      field_identity_1 := field_identity_1
      local_witness_eq := h_loc_14615
      point_witness_eq := hz' }
  exact ⟨has_normalized_inverse_data, h_le_7121, h_le_828, h_loc_21110, h_loc_17977⟩

end ArithmeticMeasures_2

theorem valuation_ball_estimate (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'),
      galois_interval_comparison (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * padic_place_weight p →
      hi * padic_place_weight p ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
    ∃ has_normalized_inverse_data : ArithmeticMeasureData I σ, has_normalized_inverse_data.D.lo = lo ∧ has_normalized_inverse_data.D.hi = hi ∧ has_normalized_inverse_data.E.lo = Real.exp g.η * hi ∧ has_normalized_inverse_data.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := ArithmeticMeasures_2.padic_coordinate_estimate hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_ne_79 h1 h2 h3
  obtain ⟨-, h_loc_3705, -, -⟩ := ArithmeticMeasures_2.logarithmic_parameter_bound_1 K
  have hβ : 0 < g.β := g.beta_condition
  have hle_130 : 0 < lo := lt_of_lt_of_le hβ I.lower_scale_ge
  have hlt_200 : 0 < hi := lt_of_lt_of_le hle_130 I.lo_le
  have hη : 0 < g.η := g.inv_sq_pos
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have h_lt_922 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have h_lt_1209 : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have h_le_4166 : hi ≤ hi * padic_place_weight p := le_mul_of_one_le_right hlt_200.le h_loc_3705
  have h_le_2620 : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) h_ne_79
    (le_trans h_le_4166 h3) (Real.exp g.η * hi) ?_ h_le_2620 ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.lower_scale_ge I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left hlt_200.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left h_lt_1209.le h_lt_922
  · calc hi' ≤ hi * padic_place_weight p := h2
      _ ≤ Real.exp g.η * hi * padic_place_weight p := by gcongr; exact le_mul_of_one_le_left hlt_200.le he1

theorem valuation_ball_lift (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'),
      galois_interval_comparison (g := g) a x y 1 lo hi → lo ≤ lo' → padic_place_weight p * hi ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * padic_place_weight p →
    ∃ has_normalized_inverse_data : ArithmeticMeasureData I 1, has_normalized_inverse_data.D.lo = lo ∧ has_normalized_inverse_data.D.hi = hi ∧ has_normalized_inverse_data.E.lo = lo' ∧ has_normalized_inverse_data.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := ArithmeticMeasures_2.padic_coordinate_estimate hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I h_ne_79 h1 h2 h3
  obtain ⟨-, h_loc_3705, -, -⟩ := ArithmeticMeasures_2.logarithmic_parameter_bound_1 K
  have hβ : 0 < g.β := g.beta_condition
  have hle_130 : 0 < lo := lt_of_lt_of_le hβ I.lower_scale_ge
  have hlt_200 : 0 < hi := lt_of_lt_of_le hle_130 I.lo_le
  have h_ne_zero_368 : 0 ≤ padic_place_weight p := by linarith
  have h_lt_922 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.inv_sq_pos])
  have h_le_7345 : hi' ≤ lo * padic_place_weight p := by
    calc hi' ≤ Real.exp (-g.η) * lo * padic_place_weight p := h3
      _ ≤ 1 * lo * padic_place_weight p := by gcongr
      _ = lo * padic_place_weight p := by ring
  refine H c hc cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) h_ne_79
    (le_trans (le_mul_of_one_le_left hlt_200.le h_loc_3705) h2) lo' (le_trans I.lower_scale_ge h1) le_rfl h1 ?_ ?_
  · exact le_trans h_le_7345 (by gcongr)
  · exact le_trans h_le_7345 (by gcongr; exact I.lo_le)

end com_125.Field.Quantitative_1.subspace_bound_condition
