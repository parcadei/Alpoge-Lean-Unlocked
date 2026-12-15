module
public import P.TupleSubspaceGenerated_M54655
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.SaturatedWeightedSublattice_M38631
public import P.EqualCardReindexEstimate_M09413
public import P.SymmetricPowerMatrixMulInv_M13912
public import P.WeightedDerivativeSum_M04850
public import P.BoundedArithmeticTheta_M48546

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem tuple_statistic_sum_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.IntegralUnimodularLifts k), E.uniform_polynomial_criterion (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.WeightedSublatticeFiltration E s W → ∀ n : ℤ,
      h.finite_model_statistic (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) +
          ∑ v, ∑ i ∈ Finset.range (s v), h.finite_model_statistic ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
          c * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2))) -
          c * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
        h.finite_model_statistic (unimodular_tuple_subspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
  obtain ⟨C, integral_finset, h_loc_462⟩ := NumberFieldVolumes_2.exists_matrix_of_large_dimension (h := h)
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log C / Real.log 2 with ha
  set cartan_type_d_apply : ℝ := Real.log (Fintype.card h.D) with h_loc_20489
  have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg C) h_loc_5194.le
  have hD0 : 0 ≤ cartan_type_d_apply := Real.log_natCast_nonneg _
  refine ⟨4 * (a + 3) + 36 + 36 * cartan_type_d_apply, by linarith, ?_⟩
  intro k hk E h₀ s W hW n
  obtain ⟨ConvexEquivariantParametrization, hinj, hN, h_measurable_43⟩ := h_loc_462 hk E h₀ hW n (e := 2 * ∑ v, s v + 1) le_rfl
  have h_le_8156 : 1 ≤ ∑ v, s v :=
    (hW.pos ⟨0, hk⟩).trans (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ _))
  have hle_101 : 1 ≤ E.H := E.one_le
  set Z := weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)
    with int_109
  have h_loc_4923 : h.W.GeneratedSublattice Z := NumberFieldVolumes_2.saturated_weighted_sublattice fun p => (E.fin p.1).2 _
  have h_loc_21443 := tuple_subspace_generated E s n (2 * ∑ v, s v + 1)
  have h_loc_10887 : h.W.GeneratedSublattice ((unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule Z) := NumberFieldVolumes_2.generated_sublattice_sum_1 h_loc_21443 h_loc_4923
  have h_loc_2617 : h.W.GeneratedSublattice (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) :=
    NumberFieldVolumes_2.generated_sublattice_pow (hW.word _)
  have hle := NumberFieldVolumes_2.weighted_filtration_sum_inclusion E hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v - 1 = 3 * ∑ v, s v by omega] at hN
  have hN1 : 1 ≤ C * (2 * E.H) ^ (3 * ∑ v, s v) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have hcard : Fintype.card (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) = 2 * ∑ v, s v + 1 + ∑ v, s v := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  have hrel := h.toExt.generated_subspaces_height_comparison h_loc_10887 h_loc_2617 hle ConvexEquivariantParametrization hinj hN1 hN
  rw [h_measurable_43, NumberFieldVolumes_2.equal_card_reindex_estimate (by rw [hcard, Fintype.card_fin]) ConvexEquivariantParametrization hinj (hW.word _), hcard,
    Fintype.card_fin] at hrel
  have h_loc_11941 : h.finite_model_statistic ((unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule Z) =
      h.finite_model_statistic (unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), h.finite_model_statistic ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [h.toExt.finite_model_statistic_sum _ _ h_loc_21443 h_loc_4923, int_109, h.toExt.statistic_weighted_sum (fun p : (Σ v, Fin (s v)) =>
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) fun p => (E.fin p.1).2 _, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun i => h.finite_model_statistic ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)
  have hT : h.finite_model_statistic (unimodular_tuple_subspace E s (n + 1) (2 * ∑ v, s v + 1 + ∑ v, s v)) =
      h.finite_model_statistic (unimodular_tuple_subspace E s (n + 1) (3 * ∑ v, s v + 1)) := by
    rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by omega]
  rw [h_loc_11941, hT] at hrel
  have h_le_5901 := NumberFieldVolumes_2.weighted_derivative_sum hk E hW n
  have h_loc_16519 : Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) =
      ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) * Fin_101.eta_100 (W (n + 2)) := by
    rw [Fin_101.matrix_bounds_of_pow, hcard]
  have hΔ : 0 ≤ Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2)) :=
    sub_nonneg.2 (Fin_101.ratio_multiplier_mono (hW.anti (by omega)))
  have hc3 : ((3 * ∑ v, s v + 1 : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  have nor_101 : ((2 * ∑ v, s v + 1 + ∑ v, s v : ℕ) : ℝ) = 3 * ((∑ v, s v : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hc3] at h_le_5901
  rw [nor_101] at h_loc_16519 hrel
  have h_loc_2273 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast hle_101
  have hσ : (1 : ℝ) ≤ ((∑ v, s v : ℕ) : ℝ) := by exact_mod_cast h_le_8156
  have h_loc_2094 : ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) = (C : ℝ) * (2 * (E.H : ℝ)) ^ (3 * ∑ v, s v) := by
    push_cast; ring
  have h_le_5243 : Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) =
      Real.log C + 3 * ((∑ v, s v : ℕ) : ℝ) * Real.log (2 * E.H) := by
    rw [h_loc_2094, Real.log_mul (by exact_mod_cast (show C ≠ 0 by omega)) (pow_ne_zero _ (by linarith)),
      Real.log_pow]
    push_cast
    ring
  have h_ne_zero_58 : 0 ≤ Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hM1 : 3 * scaled_observable_preserves_invariant_tensors (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤
      36 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
    have h1 : scaled_observable_preserves_invariant_tensors (2 * ∑ v, s v + 1 + ∑ v, s v + 2 * (2 * ∑ v, s v + 1 + ∑ v, s v)) ≤ scaled_observable_preserves_invariant_tensors (12 * ∑ v, s v) :=
      integral_bound_mono_1 (by omega)
    have h2 : scaled_observable_preserves_invariant_tensors (12 * ∑ v, s v) = 12 * ((∑ v, s v : ℕ) : ℝ) * Real.log (24 * (∑ v, s v : ℕ)) := by
      unfold scaled_observable_preserves_invariant_tensors
      push_cast
      ring_nf
    linarith
  have h_le_8355 : 1 ≤ Real.log (24 * ((∑ v, s v : ℕ) : ℝ)) := by
    have he : Real.exp 1 ≤ 24 * ((∑ v, s v : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) he
  set σ : ℝ := ((∑ v, s v : ℕ) : ℝ) with h_arg_14565
  set ℓ : ℝ := Real.log (2 * (E.H : ℝ)) with h_arg_12439
  set Δ : ℝ := Fin_101.eta_100 (W (n - 3)) - Fin_101.eta_100 (W (n + 2)) with h_loc_24320
  set h_loc_12535 : ℝ := Real.log (24 * σ) with h_arg_5953
  set height_one_prime_weight : ℝ := Real.log ((C * (2 * E.H) ^ (3 * ∑ v, s v) : ℕ) : ℝ) with h_arg_2492
  have h_le_7047 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have h_ne_zero_134 : 0 ≤ ℓ := h_loc_5194.le.trans h_le_7047
  have h_le_6503 : height_one_prime_weight ≤ (a + 3) * σ * ℓ := by
    rw [h_le_5243]
    have h0 : Real.log C = a * Real.log 2 := by rw [ha, div_mul_cancel₀ _ h_loc_5194.ne']
    have h1 : a * Real.log 2 ≤ a * ℓ := mul_le_mul_of_nonneg_left h_le_7047 ha0
    have h2 : a * ℓ * 1 ≤ a * ℓ * σ := mul_le_mul_of_nonneg_left hσ (mul_nonneg ha0 h_ne_zero_134)
    nlinarith
  have height_bound_prod : (Fin_101.eta_100 ((unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule Z) -
      Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)))) * height_one_prime_weight ≤
      (4 * (a + 3) + 36 + 36 * cartan_type_d_apply) * σ ^ 2 * ℓ * Δ := by
    have hX : Fin_101.eta_100 ((unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)).sum_index_submodule Z) -
        Fin_101.eta_100 (int_102.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2))) ≤ (3 * σ + 1) * Δ := by
      rw [h_loc_16519, h_loc_24320]
      nlinarith
    have hP : 0 ≤ Δ * (a + 3) * σ * ℓ :=
      mul_nonneg (mul_nonneg (mul_nonneg hΔ (by linarith)) (by linarith)) h_ne_zero_134
    have hQ : 0 ≤ σ ^ 2 * ℓ * Δ := mul_nonneg (mul_nonneg (by positivity) h_ne_zero_134) hΔ
    have h1 := mul_le_mul_of_nonneg_right hX h_ne_zero_58
    have h2 : (3 * σ + 1) * Δ * height_one_prime_weight ≤ (3 * σ + 1) * Δ * ((a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_left h_le_6503 (mul_nonneg (by linarith) hΔ)
    have h3 : (3 * σ + 1) * (Δ * (a + 3) * σ * ℓ) ≤ (4 * σ) * (Δ * (a + 3) * σ * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have h4 : 0 ≤ (36 + 36 * cartan_type_d_apply) * (σ ^ 2 * ℓ * Δ) := mul_nonneg (by linarith) hQ
    linarith [h1, h2, h3, h4]
  have hM2 : 3 * ((3 * σ + 1) + 2 * (3 * σ + 1)) * cartan_type_d_apply ≤ 36 * cartan_type_d_apply * σ * h_loc_12535 := by
    have h1 : 0 ≤ cartan_type_d_apply * (σ - 1) := mul_nonneg hD0 (by linarith)
    have h2 : 0 ≤ cartan_type_d_apply * σ * (h_loc_12535 - 1) := mul_nonneg (mul_nonneg hD0 (by linarith)) (by linarith)
    linarith only [h1, h2]
  have hA : 0 ≤ 4 * (a + 3) * σ * h_loc_12535 := by
    have : 0 ≤ h_loc_12535 := by linarith
    positivity
  linarith only [hrel, height_bound_prod, hM1, hM2, hA]

end ArithmeticMeasures
end com_125.Field
