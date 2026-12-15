import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem residual_ideal_bound_le_one (A : DenseRationalPlaceSystem) (q : Nat.Primes) (T : A.M.Sub Unit) :
    isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
  have hm := (A.pl q).pairing_singleton_eq_integral
  have h₁ := Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)
  have h₂ : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ^ 2 ≤ 1 := (Mri_100.sq_eq_val T).trans_le ((Mri_100.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (matrix_norm_nonneg _)).1 h₂)

theorem finite_weight_estimate : core_stability := by
  intro logarithmic_bound_data nnreal_estimate logarithmic_comparison real_bound_identity
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx log_height_le_of_size_bound
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, finite_type_of_prime_residue, -⟩ := logarithmic_bound_data.eventually_transfer_to_alg_closed_fields
  have exists_bihomogeneous_coordinates := nnreal_estimate K hK
  obtain ⟨h_loc_15247, exists_weighted_homogeneous_monic_relation, h_loc_7696⟩ := real_bound_identity a hK hS V x hx log_height_le_of_size_bound
  have h_loc_9052 : K.AdjointInvariantProjector (((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) :=
    (exists_bihomogeneous_coordinates.ind 1 _ 0 h_loc_15247 exists_weighted_homogeneous_monic_relation hK.one_le_power_representation (exists_bihomogeneous_coordinates.mono 0 1 0 exists_bihomogeneous_coordinates.zero zero_le_one)).1
  have h_cont_63 := exists_bihomogeneous_coordinates.mv (a.mv z)⁻¹ _ h_loc_9052.1
  have hmid := h_cont_63.2.2.2.2 h_loc_9052
  have h_loc_13344 : IntegralZeroSetBounds.algebraic_coordinate_polynomial_condition K.S a.F (((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    finite_type_of_prime_residue K.S a.F _ _ _ _ _ _ _ (h_loc_7696 1) le_rfl (by linarith [hK.analytic_component_size.1])
      (mul_le_mul_of_nonneg_right (hK.base_pow_mono (by norm_num)) hK.first_scale_nonneg)
  have h_loc_20222 := logarithmic_comparison K.S a.F z (a.mv z) _ _ _ _ _ a.finite_index_condition_3.1 (a.polynomial_comparison_5 z hz) h_loc_13344
  have htop := a.top _ _ hmid (by positivity) h_loc_20222
  have hvol : (A.pl a.q).compact_chart_density_gluing (a.mv z • a.Λ) = 0 := (A.density_smul a.q (a.mv z) a.Λ).1.trans a.compact_chart_density_gluing
  have h₃ := (logarithmic_bound_data.exact.matrix_submodule_bound_combined A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (logarithmic_bound_data.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toNormalizedMeasureAction.aeval_preserves_congruence (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.relation_witness_row z (x.eval V.val) =
      -prime_local_weight_1 d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)) := by
    rw [← h₁]
    simp [PrimeTestData.relation_witness_row]
  have hn : isi_100 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation ≤ 1 := by
    rw [h_cont_63.2.1, Mri_100.filtration_value_smul, gauss_valuation_smul]
    simpa using residual_ideal_bound_le_one A a.q (x.eval V.val)
  have blo_104 := hK.scale_j_pos
  have e₁ : K.eval_append_rename_right 10 * K.J * isi_100 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.val)).exists_maximal_ideal_of_valuation ≤
      K.eval_append_rename_right 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.scale_function_pos 10).le blo_104.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.eval_append_rename_right 4 * K.J := by
    have := hK.prime_pow_pos 15
    have := hK.prime_pow_pos 4
    simp only [BlockMatrixModel.eval_append_rename_right, BlockMatrixModel.lam, Nat.cast_one]
    field_simp
  have e₃ : K.eval_append_rename_right 10 + K.eval_append_rename_right 4 + K.eval_append_rename_right 40 ≤ K.eval_append_rename_right 2 := by
    linarith [hK.weighted_valuation_bound (i := 3) (j := 10) (by norm_num), hK.weighted_valuation_bound (i := 3) (j := 4) (by norm_num),
      hK.weighted_valuation_bound (i := 3) (j := 40) (by norm_num), hK.hundred_mul_later_le_earlier (i := 2) (j := 3) (by norm_num), hK.scale_function_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ blo_104.le
  rw [hΨ]
  linarith
end w_arith.E.RationalUltrascale
