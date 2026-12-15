import P.BoundedAdjointLattice_M93939
import P.MatrixActionMemOfMapsLe_M07785
import P.GeneratedSublatticeOfWeightParity_M54562
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

private theorem paired_integrals_eq_sum_norms (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    paired_integrals_eq_diagonal n κ a = κ * ∑ l ∈ Finset.range n, (norm_kronecker_eq_mul a l : ℝ) := by
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, number_field_zeta_condition.norm_kronecker_eq_mul, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def finite_counting_condition_2 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → weight_vector_condition a a' →
    0 ≤ paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' ∧ paired_integrals_eq_diagonal n κ a - paired_integrals_eq_diagonal n κ a' ≤ n * κ

theorem finite_index_criterion_12 : finite_counting_condition_2 := by
  intro n κ a a' hκ hi
  simp only [paired_integrals_eq_sum_norms]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((norm_kronecker_eq_mul a l : ℝ) - norm_kronecker_eq_mul a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def finite_family_condition_33 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ}
        (S : PrimeCutoffData d n) (s : ℤ × ℤ),
    A.type_a_weight_parity_condition y → F.BoundedAdjointLattice s → A.type_a_weight_parity_condition (F.finsum_eq_finsum_fibers s) ∧ weighted_atlas_transform.is_bounded_integral_filtration (F.finsum_eq_finsum_fibers s) (k * ρ) ∧
        (F.finsum_eq_finsum_fibers s).mul_volume_ball_le_lintegral_of_circle_average = k * y.mul_volume_ball_le_lintegral_of_circle_average ∧
      d.D (F.finsum_eq_finsum_fibers s) ≤ F.prime_cutoff_weight S + (k * ρ : ℝ) ^ 2 * ht s

theorem configuration_translation_filtration_and_bound : finite_family_condition_33 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := matrix_measure_bound_holds F s hs
  have hR : F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons = k * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.r_eq_of_denominator_ne_zero]
  have hz : ∀ v, F.integral_tuple_of_filtration.z v = A.aeval_preserves_congruence (F.translation v) y := F.point_eq_translation_smul
  refine ⟨DenseRationalPlaceSystem.weight_parity_transform F.integral_tuple_of_filtration.toData_1 F.integral_tuple_of_filtration.fin (eventually_bounded_family_relation_of_mem_adjoin s), hR ▸ PrimeMatrixConstructions.integral_filtration_at_infty F.integral_tuple_of_filtration hoff,
    ?_, ?_⟩
  · simp [ConfigurationTranslations.finsum_eq_finsum_fibers, PrimeMatrixConstructions.projection_weight_eq_sum_1 F.integral_tuple_of_filtration hoff, hz, NormalizedMeasureAction.projection_coloring_invariant]
  · have h := S.uniform_box_bounds_1.log_bound_5 F.integral_tuple_of_filtration s hs.1 hoff
    simp only [hz, d.degree_invariant_of_weight_parity _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.bounded_weight_decomposition] at h
    simp only [ConfigurationTranslations.finsum_eq_finsum_fibers, ConfigurationTranslations.prime_cutoff_weight]
    push_cast at h ⊢
    linarith

private theorem integral_of_fiberwise_tests {A : DenseRationalPlaceSystem} {σ : Type} [DecidableEq σ] {Z : σ → residue_measure} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.integral_tuple_of_filtration.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin s)) :
    isi_100 (F.finsum_eq_finsum_fibers s).exists_maximal_ideal_of_valuation ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (F.integral_tuple_of_filtration.map_111 (e + 1)) -
        (2 * F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (F.integral_tuple_of_filtration.z v).mul_volume_ball_le_lintegral_of_circle_average - F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons * (F.integral_tuple_of_filtration.arithmetic_compatibility_of_three_comparisons + 1) * A.M.paired_integrals_eq_diagonal -
        (∑ v, (F.integral_tuple_of_filtration.z v).mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  have hlg := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair F.integral_tuple_of_filtration.toData_1 hs.1
  have h_loc_21451 := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 F.integral_tuple_of_filtration.toData_1 hs.1
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion F.integral_tuple_of_filtration.toData_1 hs] at hlg h_loc_21451
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  rw [Mri_100.centered_norm_sq hm, ConfigurationTranslations.finsum_eq_finsum_fibers, h_loc_21451]
  linarith

def finite_index_condition_15 : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.BoundedAdjointLattice s →
        F.BoundedAdjointLattice s' → isi_100 (F.finsum_eq_finsum_fibers s).exists_maximal_ideal_of_valuation = isi_100 (F.finsum_eq_finsum_fibers s').exists_maximal_ideal_of_valuation

theorem finite_index_estimate_8 : finite_index_condition_15 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ isi_100 (F.finsum_eq_finsum_fibers s).exists_maximal_ideal_of_valuation := dist_nonneg
  have h₀' : 0 ≤ isi_100 (F.finsum_eq_finsum_fibers s').exists_maximal_ideal_of_valuation := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, integral_of_fiberwise_tests F s (matrix_measure_bound_holds F s hs),
    integral_of_fiberwise_tests F s' (matrix_measure_bound_holds F s' hs')]

end ExplicitBounds_1.FiniteWeights_6
