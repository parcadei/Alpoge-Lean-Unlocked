import P.CardCommonZerosLeOfNotDvd_M38318
import Q.PolynomialBoundOfScaling_M77866
import P.EigenvalueValuationEqOfIntegralLeftMul_M19792
import P.HermitianPairingEqTwiceNormSq_M04901

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1

section h_arg_4184
open MultivariatePolynomial_2 MvPolynomial
open scoped Polynomial

theorem weighted_rank_polynomial_induction (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, MatrixNormScaling w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → weighted_polynomial_relation_1 w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ weighted_polynomial_relation_1 w (quadratic_update_recursive_bound l M) H ∧
        ∀ τ, IndicatorDecomposition rk τ → Pai_100 T τ → le_support_weight w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [quadratic_update_recursive_bound] using weighted_polynomial_relation_1.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, h_loc_4279, h_loc_16544, h_subset_144, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_loc_16544, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h_loc_16544; exact hP h_loc_16544
    have hN₁ := hN.integral_condition_of_dvd hP hd
    have hl₁ := mem_supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_loc_7919, hQl, hQ⟩ := exists_coprime_singular_locus_bound (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_loc_10868, h_mem_710, hs'', h_loc_9784, h_arg_7993⟩ :=
      elim hT.weight_pos_1 hT.index_eq_of_minor_eq hP₁ hPQ hl₁ hQl hN₁ h_loc_7919 hs' hM'
    obtain ⟨H', h_le_7456, h_loc_9231, h_arg_12584⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR h_loc_10868 h_mem_710 hs'' h_loc_9784
    refine ⟨H * H', mul_ne_zero hH h_le_7456, ?_, fun τ ht hc h => ?_⟩
    · show weighted_polynomial_relation_1 w (2 * M + quadratic_update_recursive_bound l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact h_loc_4279.mul h_loc_9231
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_subset_144
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_loc_16544, map_mul] at h
      have h₁ := h.cancel_nonzero_differentiable_factor hU
      rw [h_arg_12584 τ ht hc (h_arg_7993 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end h_arg_4184

section h_arg_12312
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

theorem uniform_weight_filtration_bound (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], fueter_polya_parameter_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fueter_polya_parameter_bound d n M) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0 := by
  intro p _ h_loc_6066 K _ _ _ N θ Q hθ hN hQ hω
  have h_lt_258 : quadratic_update_recursive_bound (n * d) M < p := h_loc_6066
  by_contra h_ne_zero_368
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_mem_1729 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_loc_4279, h_loc_1925⟩ := weighted_rank_polynomial_induction (n * d) M (MultivariatePolynomial_2.vector_weight_scaling (p := p) (n := d) (k := K)) (rename number_field_polynomial_property.eigenvalue_valuation_eq_of_integral_left_mul Q) _ _
    (fun h => h_ne_zero_368 (rename_injective number_field_polynomial_property.eigenvalue_valuation_eq_of_integral_left_mul number_field_polynomial_property.relation_term_map_injective_1 (by simpa using h)))
    (number_field_polynomial_property.rename_mem_supported Q) (number_field_polynomial_property.renamed_polynomial_weight_bound hQ) (Nat.succ_pos _) h_mem_1729
  obtain ⟨H₀, rfl, exists_weighted_homogeneous_monic_relation⟩ := MultivariatePolynomial_2.PolynomialCoefficients_10.exists_bounded_degree_rename h_lt_258 h_loc_4279
  refine hH ?_
  rw [number_field_polynomial_property.lar_100 h_lt_258 exists_weighted_homogeneous_monic_relation fun ω h => ?_, map_zero]
  have h2 := h_loc_1925 (MultivariatePolynomial_2.trans (integer_witt_lift p K ω)) (MultivariatePolynomial_2.translation_indicator_decomposition _) (MultivariatePolynomial_2.shift_translation_compatible _) (by
    rw [number_field_polynomial_property.rename_commutes_with_substitution]
    exact number_field_polynomial_property.weighted_degree_rename_bound hθ (hω ω h))
  rw [MultivariatePolynomial_2.constant_coeff_translation, MultivariatePolynomial_2.ev, aeval_rename] at h2
  simpa [Function.comp_def, integer_witt_lift_coeff_zero, aeval_eq_eval] using h2

theorem is_term_grouped_coefficients : card_common_zeros_le_of_not_dvd := by
  unfold card_common_zeros_le_of_not_dvd
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I hI => ?_
  have exists_weighted_homogeneous_monic_relation : D p K I Q ∈ weight_filtration_1 p dep K 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fueter_polya_parameter_bound d n M) →
      D p K I Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => mem_weight_submodule_iff.2 fun a ha => by
    have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
    have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith
  have h0 := uniform_weight_filtration_bound d n M p hp K _ θ _ hθ hN (number_field_polynomial_property.eval_mem_degree_filtration hn h_loc_23822 exists_weighted_homogeneous_monic_relation)
    fun ω h => number_field_polynomial_property.eval_mem_witt_weight_filtration hn ω (hind ω h)
  rw [← number_field_polynomial_property.eval_subst_and_chain_rule hn z, h0, map_zero]

end h_arg_12312

end w_arith.ConstantTuple_1
