import P.NumberFieldPolynomialProperty_M87160
import P.MemIffSupportWeightLe_M28137
import Q.PolynomialBoundOfScaling_M77866
import P.EigenvalueValuationEqOfIntegralLeftMul_M19792
import P.HermitianPairingEqTwiceNormSq_M04901

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem coefficient_bound_mono {T T' : Finset ι} (h : T ⊆ T') (l : ι) : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T' l := by
  unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem weight_filtration_submodule_mono {dep : ι → ℕ} {y : WittCoordinateLift p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : weight_filtration_submodule dep K y ω θ ≤ weight_filtration_submodule dep K y ω' θ :=
  fun _ hQ => mem_weight_submodule_iff.2 fun a ha => (mem_weight_submodule_iff.1 hQ a ha).trans_le (adjoint_bound_mono h a)

end Index

theorem polynomial_atlas_condition_holds_1 : filtration_comparison_of_congruence := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [weight_filtration_congr_1 fun l hl => witt_lift_truncate_congr (h l ?_)]
  · exact weight_filtration_submodule_mono (coefficient_bound_mono hT)
  · by_contra h'
    exact hl (by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h'])

section Span
open MultivariatePolynomial_2
open scoped Polynomial

private theorem positive_degree_specialization (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : MatrixNormScaling w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : weighted_polynomial_relation_1 w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ weighted_polynomial_relation_1 w (w_arith.ConstantTuple_1.quadratic_update_recursive_bound l M) H ∧
      ∀ τ, IndicatorDecomposition rk τ → Pai_100 T τ → le_support_weight w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show weighted_polynomial_relation_1 w 0 1 by simpa using weighted_polynomial_relation_1.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, h_loc_4279, h_loc_16544, h_subset_144, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [h_loc_16544, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using h_loc_16544)
    have hN₁ := hN.integral_condition_of_dvd hP hd
    have hl₁ := mem_supported_of_dvd hl hP hd
    obtain ⟨Q, hPQ, h_loc_7919, hQl, hQ⟩ := exists_coprime_singular_locus_bound (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, h_loc_10868, h_mem_710, hs'', h_loc_9784, h_arg_7993⟩ :=
      elim hT.weight_pos_1 hT.index_eq_of_minor_eq hP₁ hPQ hl₁ hQl hN₁ h_loc_7919 (by omega) hM'
    obtain ⟨H', h_le_7456, h_loc_9231, h_arg_12584⟩ := ih _ R N' s' hR h_loc_10868 h_mem_710 hs'' h_loc_9784
    refine ⟨H * H', mul_ne_zero hH h_le_7456, h_loc_4279.mul h_loc_9231, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := h_subset_144
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [h_loc_16544, map_mul] at h
      have h₁ := h.cancel_nonzero_differentiable_factor hU
      rw [h_arg_12584 τ ht hc (h_arg_7993 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end Span

private theorem lar_100 (d n M p : ℕ) [Fact p.Prime] (hp : w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ weight_filtration_1 p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n M) →
      Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) : Q = 0 := by
  by_contra h_ne_zero_368
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h_mem_1729 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, h_loc_4279, h_loc_1925⟩ := positive_degree_specialization (n * d) M (MultivariatePolynomial_2.vector_weight_scaling (p := p) (n := d)
    (k := K)) (rename number_field_polynomial_property.eigenvalue_valuation_eq_of_integral_left_mul Q) _ _
    (fun h => h_ne_zero_368 (rename_injective number_field_polynomial_property.eigenvalue_valuation_eq_of_integral_left_mul number_field_polynomial_property.relation_term_map_injective_1 (by simpa using h)))
    (number_field_polynomial_property.rename_mem_supported Q) (number_field_polynomial_property.renamed_polynomial_weight_bound hQ) (Nat.succ_pos _) h_mem_1729
  obtain ⟨H₀, rfl, exists_weighted_homogeneous_monic_relation⟩ := MultivariatePolynomial_2.PolynomialCoefficients_10.exists_bounded_degree_rename hp h_loc_4279
  refine hH ?_
  rw [number_field_polynomial_property.lar_100 hp exists_weighted_homogeneous_monic_relation fun ω h => ?_, map_zero]
  have h2 := h_loc_1925 (MultivariatePolynomial_2.trans (integer_witt_lift p K ω)) (MultivariatePolynomial_2.translation_indicator_decomposition _) (MultivariatePolynomial_2.shift_translation_compatible _) (by
    rw [number_field_polynomial_property.rename_commutes_with_substitution]
    exact number_field_polynomial_property.weighted_degree_rename_bound hθ (hω ω h))
  rw [MultivariatePolynomial_2.constant_coeff_translation, MultivariatePolynomial_2.ev, aeval_rename] at h2
  simpa [Function.comp_def, integer_witt_lift_coeff_zero, aeval_eq_eval] using h2

theorem number_field_polynomial_property_holds_1 : number_field_polynomial_property := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_loc_23822 hθ hN hQ hω z
  refine eval_derivative_eq_zero.2 fun I hI => ?_
  have exists_weighted_homogeneous_monic_relation : D p K I Q ∈ weight_filtration_1 p dep K 1 N := mem_iff_support_weight_le.2 fun a ha =>
    (mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 I hQ) a ha).trans (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ w_arith.ConstantTuple_1.fueter_polya_parameter_bound d n M) :
      D p K I Q ∈ weight_filtration_submodule dep K (integer_witt_lift p K fun l => eval ω (Ξ l)) 1 θ := mem_weight_submodule_iff.2 fun a ha => by
    have h1 := mem_weight_submodule_iff.1 (monomial_mem_weight_filtration I (hω ω h)) a ha
    have h2 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ finrank_adjoin_le_card_of_galois_labels p 1 a :=
      adjoint_bound_mono (fun l => by unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> simp) a
    linarith
  have h0 := lar_100 d n M p hp K _ θ _ hθ hN (number_field_polynomial_property.eval_mem_degree_filtration hn h_loc_23822 exists_weighted_homogeneous_monic_relation)
    fun ω h => number_field_polynomial_property.eval_mem_witt_weight_filtration hn ω (hind ω h)
  rw [← number_field_polynomial_property.eval_subst_and_chain_rule hn z, h0, map_zero]

end ExplicitBounds_1.ArithmeticGrowth
