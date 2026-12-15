module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.DegreeFiltrationFormula_M90104
public import P.HeightBoundOfLocalBounds_M18767
public import P.ReprEqTraceMul_M01379
public import P.FiniteModelStatisticLeSumHeight_M11731

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace GaloisCardinality
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem card_observable_filtration_1 {k : ℕ} (R : Fin k → ℕ) : Fintype.card (PrimeMatrixMethods.ObservableFiltrationHypotheses R) = 2 * ∑ v, R v := by
  simp [PrimeMatrixMethods.ObservableFiltrationHypotheses, Fintype.card_sigma, Finset.mul_sum]

theorem sum_log_bounds_le {extension_set_of_finset d H : ℝ} (extension_size_le : 1 ≤ extension_set_of_finset) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (extension_set_of_finset * (2 * H) ^ (e - 1)) + 3 * scaled_observable_preserves_invariant_tensors (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log extension_set_of_finset + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have h_le_5947 : 2 ≤ 2 * H * n := by nlinarith
  have h_le_861 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) h_le_5947
  have h_le_3902 : 0 ≤ Λ := exc_100.le.trans h_le_861
  have h_lt_409 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have h_ne_zero_311 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  have h_le_6173 : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log extension_set_of_finset / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg h_ne_zero_311 exc_100.le
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := div_nonneg h_le_6173 exc_100.le
  have hca : Real.log extension_set_of_finset = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have h_le_4309 : Real.log extension_set_of_finset ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left h_le_861 ha0
  have h_le_4415 : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left h_le_861 analytic_polynomial_condition_of_special_linear
  have hsplit : (80 + 20 * (Real.log extension_set_of_finset + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have h_loc_12726 : Real.log (extension_set_of_finset * (2 * H) ^ (e - 1)) = Real.log extension_set_of_finset + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have h_lt_922 : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have pol_110 : Real.log (extension_set_of_finset * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [h_loc_12726]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul h_lt_922 hlH h_lt_409 (by positivity)
    linarith
  have h_loc_20933 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have h_loc_3459 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have polynomial_relation_iff : scaled_observable_preserves_invariant_tensors (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold scaled_observable_preserves_invariant_tensors
    exact mul_le_mul h_loc_20933 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have combined_bound_eq : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have h_loc_15197 : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul combined_bound_eq h_le_4415 h_le_6173 (by positivity)
    linarith
  have h_le_8034 : ((2 * n : ℕ) : ℝ) * Real.log (extension_set_of_finset * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left pol_110 (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h_le_5634 : 0 ≤ a * Λ := mul_nonneg ha0 h_le_3902
  have h_loc_23906 : 0 ≤ b * Λ := mul_nonneg analytic_polynomial_condition_of_special_linear h_le_3902
  have shifted_commutator_sandwich_eq_zero : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn h_le_5634
  have mul_106 : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn h_loc_23906
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn h_le_3902
  have scaled_product_le_scaled_sq : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have connected_invariant_open_comparison : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have card_orthogonal_set_le : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have deformed_anticommutator : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have cubic_parameter_bound : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have delta_le_initial_mul_pow_two : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at h_le_8034
  rw [cubic_parameter_bound] at h_loc_15197
  rw [delta_le_initial_mul_pow_two]
  have h_loc_21978 : 3 * scaled_observable_preserves_invariant_tensors (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← deformed_anticommutator]; linarith
  linarith

theorem unimodular_tuple_estimate_1 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Finset (PadicComplexValuation L)) (x : PadicComplexValuation L → ℝ),
    (∀ p ∈ s, ∃ E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e))) →
    ∑ p ∈ s, x p * h.log_place_weight p ≤
      2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, h.height_1 (E.z v) + c * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
  classical
  obtain ⟨extension_set_of_finset, extension_size_le, hN⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log extension_set_of_finset + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, homogeneous_pred⟩ := NumberFieldGalois_10.finite_model_statistic_le_sum_height h E
  set c := 80 + 20 * (Real.log extension_set_of_finset + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), ∀ g : PadicComplexValuation L → ℝ,
      (∀ p ∈ s, ∃ E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k, E.IsValuationRingSpecialization p E' ∧
        g p = Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e)) →
      ∑ p ∈ s, g p * h.log_place_weight p ≤ ∑ v, h.height_1 (E.z v) + c * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
    intro e he g hg
    obtain ⟨he1, intertwine_transformed_operator⟩ := Finset.mem_Icc.1 he
    have h_loc_4955 := hN (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (observable_coordinate_house_bound E.exists_factorial_unit_threshold_of_std E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ extension_set_of_finset * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le extension_size_le (one_le_pow₀ (by linarith))
    have hm := h.model_statistic_matrix_height_bound (PrimeMatrixMethods.lam E.z E.R) hW (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e) hN1 h_loc_4955
      (s.image fun p => p.1.P)
    rw [card_observable_filtration_1, Fintype.card_fin] at hm
    have h_loc_15008 := sum_log_bounds_le (d := (Fintype.card h.D : ℝ)) extension_size_le exists_normalized_moment_derivative hH (n := E.arithmetic_compatibility_of_three_comparisons) he1 intertwine_transformed_operator
    set T := s.image fun p : PadicComplexValuation L => p.1.P with hT
    have hlo_133 : ∑ p ∈ s, g p * h.log_place_weight p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : PadicComplexValuation L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.log_place_weight, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (GaloisGroups.finite_valuation_lift h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.prime_subspace_weight P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e)))
            (int_102.Sub.sum_index_submodule ⊤ (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) (PrimeMatrixMethods.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.prime_subspace_weight P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (derivation_frame_base_change h.ω (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e)))
            (int_102.Sub.sum_index_submodule ⊤ (h.e (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) (PrimeMatrixMethods.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = ∑ v, E.R v := rfl
    rw [← h_loc_4634] at hm
    rw [hlo_133]
    linarith
  set g : ℕ → PadicComplexValuation L → ℝ := fun e p =>
    if hp : p ∈ s then Fin_101.eta_100 ((hx p hp).choose.map_111 e) - Fin_101.eta_100 (E.map_111 e) else 0 with h_arg_10410
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = Fin_101.eta_100 ((hx p hp).choose.map_111 e) - Fin_101.eta_100 (E.map_111 e) := by
    intro e p hp
    simp [h_arg_10410, hp]
  calc ∑ p ∈ s, x p * h.log_place_weight p = ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ p ∈ s, g e p * h.log_place_weight p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.arithmetic_compatibility_of_three_comparisons),
          (∑ v, h.height_1 (E.z v) + c * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, h.height_1 (E.z v) + c * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end GaloisCardinality

end com_125.Field
