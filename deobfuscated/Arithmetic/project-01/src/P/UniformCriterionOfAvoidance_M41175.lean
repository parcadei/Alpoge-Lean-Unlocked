module

public import P.ExistsRationalIntertwinerOfWeightVanis_M45816
public import P.ReductionOfCanonicalHeightHypotheses_M40256

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open MetricCone AverageEstimates

section Field
variable {K : Type} [Field K] {M : Fin_101.{0} K} {k m : ℕ}

def integral_matrix_representative (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem sample_matrix_eq_integral_cast (i : Fin (m + 1)) : weighted_atlas_transform.projective_point_matrix (field_sample_point K i : OnePoint K) = cast_int_matrix K (integral_matrix_representative i) := by
  rw [projective_point_matrix_coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [integral_matrix_representative, field_sample_point]

theorem integral_representative_size_le (i : Fin (m + 1)) : valued_linear_size (integral_matrix_representative i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [integral_matrix_representative]
  omega

theorem uniform_criterion_of_avoidance {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (weighted_transform_data_1 c h U).uniform_polynomial_criterion (x, 1) :=
  ⟨one_point_factor_ne_zero x, fun v => by simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, weighted_transform_data_1, projective_point_matrix_coe, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem paired_integral_eq_transform [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    paired_integral_term hM ν ϑ r z σ x = (ϑ • (weighted_transform_data_1 _ h (scaled_pair_sum ϑ r z σ)).exi_113 (x, 1)).represents_ultralimit_scalar_action (-(r * ϑ)) := by
  rw [pair_sum_translation_formula hM h, ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (uniform_criterion_of_avoidance h _ hx)]

theorem residual_step_smul {W : NormalizedMeasureAction K} (g : residue_coordinate_space) (z : W.M.F) (a : ℝ) :
    Mri_100.algebraic_independent_of_adjoin_eq_top ((g • z).step a) = g • (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a) : W.M.F) :=
  (Mri_100.residual_map_apply _ (W.ratio_multiplier_eq g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {k m : ℕ}

theorem exists_weighted_modular_tuple {σ : Fin k → Fin (m + 1)} (h : Function.Injective (field_sample_point ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.type_a_weight_parity_condition (Mri_100.algebraic_independent_of_adjoin_eq_top (U v))) :
    ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k, E.toData_1 = weighted_transform_data_1 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (σ v) :=
  ⟨{ toData_1 := weighted_transform_data_1 _ h U
     exists_factorial_unit_threshold_of_std := fun v => integral_matrix_representative (σ v)
     cast := fun v => sample_matrix_eq_integral_cast (σ v)
     one := fun v => by simp [integral_matrix_representative]
     fin := hU
     H := m + 1
     bound := fun v => integral_representative_size_le (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → residue_coordinate_space) {σ : Fin (2 * r) → Fin (m + 1)}

theorem scaled_sum_residual_independence (hA : UniformBoxBounds d C) (theta_pos_1 : 0 < ϑ) (fin : A.type_a_weight_parity_condition z₀) (relation_term_weight : scale_radius_condition z₀ ϑ (r * ϑ)) :
    (∀ v, A.type_a_weight_parity_condition (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := box_bound_filtration_sum hA fin (show (0 : ℝ) < ϑ from theta_pos_1) relation_term_weight
  simp only [scaled_pair_sum, indexed_filtration_subspace, residual_step_smul]
  exact ⟨fun v => (h₁ _).aeval_preserves_congruence _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.degree_invariant_of_weight_parity _ (h₁ _)⟩

theorem paired_integral_constraints (hA : UniformBoxBounds d C) (theta_pos_1 : 0 < ϑ) (fin : A.type_a_weight_parity_condition z₀) (relation_term_weight : scale_radius_condition z₀ ϑ (r * ϑ))
    (h : Function.Injective (field_sample_point ℚ ∘ σ)) :
    A.type_a_weight_parity_condition (paired_integral_term A.mass (field_sample_point ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (paired_integral_term A.mass (field_sample_point ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := scaled_sum_residual_independence g (σ := σ) hA theta_pos_1 fin relation_term_weight
  obtain ⟨E, hE, hH, -⟩ := exists_weighted_modular_tuple h h₁
  have off : ∀ v, (0 : ℚ) ≠ field_sample_point ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : eventually_bounded_family_relation_of_mem_adjoin (0, 1) = (0, 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have arithmetic_compatibility_of_three_comparisons : E.arithmetic_compatibility_of_three_comparisons = 2 * r := by simp [hE, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, weighted_transform_data_1]
  have pair_eq_code_of_equality := hA.log_bound_5 E (0, 1) isCoprime_one_right (by rw [point, hE]; exact uniform_criterion_of_avoidance h _ off)
  rw [paired_integral_eq_transform A.mass h off, d.density_shift_smul]
  refine ⟨((DenseRationalPlaceSystem.weight_parity_transform _ h₁ _).smul _).represents_ultralimit_scalar_action _, ?_⟩
  rw [point, arithmetic_compatibility_of_three_comparisons, hH, hE] at pair_eq_code_of_equality
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (pair_eq_code_of_equality.trans_eq ?_) ϑ.2
  simp [ht, weighted_transform_data_1]

theorem scaled_pair_transform_estimate (P : Nat.Primes) (h : Function.Injective (field_sample_point ℚ ∘ σ))
    (h' : Function.Injective (field_sample_point (prime_field_alg_closure P) ∘ σ)) {E : DenseRationalPlaceSystem.IntegralUnimodularTuple A (2 * r)}
    (hE : E.toData_1 = weighted_transform_data_1 _ h (scaled_pair_sum ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = integral_matrix_representative (σ v)) {δ : ℝ}
    (hδ : ∀ E' : weighted_atlas_transform.Data_1 (A.res P).M (2 * r), E.IsValuationRingSpecialization P E' → ∀ x : ℤ × ℤ, E'.uniform_polynomial_criterion (x.1, x.2) →
      dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin x))) (E'.exi_113 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : prime_field_alg_closure P) ≠ field_sample_point _ (σ v)) :
    dist (A.map_105 P (paired_integral_term A.mass (field_sample_point ℚ) ϑ r (fun i => g i • z₀) σ x))
      (paired_integral_term (A.res P).mass (field_sample_point _) ϑ r (fun i => g i • A.map_105 P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ field_sample_point ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.IsValuationRingSpecialization P (weighted_transform_data_1 _ h' (scaled_pair_sum ϑ r (fun i => g i • A.map_105 P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ sample_matrix_eq_integral_cast (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [weighted_transform_data_1, scaled_pair_sum, indexed_filtration_subspace, DenseRationalPlaceSystem.residual_action_commutes, ← map_to_residue_field_smul, DenseRationalPlaceSystem.map_to_residue_field_step]
  have key := hδ _ red (x, 1) (by simpa using uniform_criterion_of_avoidance h' _ hx)
  rw [paired_integral_eq_transform _ h off, paired_integral_eq_transform _ h' hx, DenseRationalPlaceSystem.residue_map_commutes_with_scaling, DenseRationalPlaceSystem.map_to_residue_field_smul_2, Mri_100.dist_scalar_action_1,
    MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [eventually_bounded_family_relation_of_mem_adjoin, hE] using key

end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
