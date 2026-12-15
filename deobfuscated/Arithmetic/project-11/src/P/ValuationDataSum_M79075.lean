import P.LevelParameters_M14276
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.RepresentsUltralimitScalarAction_M69696
import P.LogQuadraticBound_M82282
import P.IntegralBoundLeOne_M09622
import P.ExistsEqOfMixedMoments_M78848
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.PrimeLipschitzCriteria_M44023

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left,
    MetricCone.binary_sum_comm, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem quadratic_error_le {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (com_109 : 0 ≤ k) (δ0 : 0 ≤ δ) (polynomial_span_condition_holds : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have wed_100 : v ≤ a + k * e := by nlinarith [mul_nonneg com_109 e0, mul_le_mul_of_nonneg_left hcs com_109]
  have pullback_vector_eq : k * e ≤ k := mul_le_of_le_one_right com_109 e1
  have intertwine_transformed_operator : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_4695 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem integral_filtration_subspace_bound {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.measure_bound_condition C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.type_a_weight_parity_condition x) (hxR : weighted_atlas_transform.is_bounded_integral_filtration x R) (hT : A.GeneratedSublattice T)
    (hΛ : (A.pl q).compact_chart_density_gluing Λ = 0) (hp : (A.pl q).compact_chart_density_gluing p = 0) (blo_104 : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (isi_100 x.exists_maximal_ideal_of_valuation + δ))
    (h_mem_2089 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - δ * J * isi_100 x.exists_maximal_ideal_of_valuation ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -PrimeCounting_1.prime_fiber_weight d q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X) (hY :
        PrimeCounting_1.prime_fiber_weight d q Λ x ≤ Y) :
    k * PrimeCounting_1.masked_submodule_weight d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + (k : ℝ) ^ 2 / 2 + δ * (2 * isi_100 x.exists_maximal_ideal_of_valuation + k)) := by
  rw [pairing_self_eq_norm_sq] at h_mem_2089
  set V := x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T
  have hIR : weighted_atlas_transform.is_bounded_integral_filtration ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) R :=
    ((number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound T).smul k).mono (by simpa using hk)
  have height_bound_scaled_monomial := (PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d q p hp).2 C x _ R hC hR hx ((DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top
      hT).smul _) hxR hIR
  rw [(PrimeCounting_1.prime_lipschitz_criteria.large_parameter_bound_add A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at height_bound_scaled_monomial
  have hlip := (abs_le.1 ((PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : PrimeCounting_1.prime_fiber_weight d q p x = PrimeCounting_1.prime_fiber_weight d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold PrimeCounting_1.prime_fiber_weight; ring
  have e1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
    simpa using IntegralMatrices.size_le_of_bounded_filtration (number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound (M := A.M) T)
  have polynomial_span_condition_holds : isi_100 V.exists_maximal_ideal_of_valuation ^ 2 = isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + (k : ℝ) ^ 2 * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ^ 2 +
      2 * ((k : ℝ) * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation) := by
    rw [← valuation_data_sum, Mri_100.filtration_value_smul, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x.exists_maximal_ideal_of_valuation,
      NNReal.coe_natCast, mul_pow]
  have hcs : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation * isi_100 x.exists_maximal_ideal_of_valuation :=
    (le_abs_self _).trans (abs_bilinear_form_le_1 _ _)
  have key := mul_le_mul_of_nonneg_left (quadratic_error_le (matrix_norm_nonneg _)
    (matrix_norm_nonneg _) e1 (Nat.cast_nonneg k) hδ polynomial_span_condition_holds hcs) blo_104
  have h_loc_17015 := mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg V.exists_maximal_ideal_of_valuation)
  linarith

private theorem residual_independence_permute {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (T : A.M.Sub Unit) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top T) = Mri_100.algebraic_independent_of_adjoin_eq_top (PrimeCounting_1.permute_subspace A g T) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [A.toNormalizedMeasureAction.action_step]
  simp only [Mri_100.single_step_apply]
  split_ifs <;> simp [PrimeCounting_1.permute_subspace]

private theorem place_action_commutes_with_projection {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (y : A.M.F) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation = (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation := by
  change A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) =
    (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(A.toNormalizedMeasureAction.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average)
  rw [A.toNormalizedMeasureAction.permutation_scalar_action, A.toNormalizedMeasureAction.projection_coloring_invariant]

private theorem permute_subspace_inv_cancel {A : DenseRationalPlaceSystem} (g : configuration_permutation_subgroup) (S : A.M.Sub Unit) :
    PrimeCounting_1.permute_subspace A g (PrimeCounting_1.permute_subspace A g⁻¹ S) = S := by
  simp only [PrimeCounting_1.permute_subspace]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem local_bound_of_density_zero {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {J c log_104 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : configuration_permutation_subgroup} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.GeneratedSublattice S) (hK : A.GeneratedSublattice K)
    (hp : (A.pl q).compact_chart_density_gluing p = 0) (blo_104 : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (h_le_2334 : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → PrimeCounting_1.masked_submodule_weight d q p T ≤ J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
        + log_104)
    (hL : ∀ T, PrimeCounting_1.masked_submodule_weight d q Λ T + J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - eL ≤
        PrimeCounting_1.masked_submodule_weight d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    PrimeCounting_1.local_subspace_distance_1 A q S K ≤ J * c * Con_101.rel S K - PrimeCounting_1.masked_submodule_weight d q (g • Λ) S -
        PrimeCounting_1.masked_submodule_weight d q Λ K + 4 + 2 * log_104 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have analytic_condition_12 := permute_subspace_inv_cancel g S
  have hS' : A.GeneratedSublattice (PrimeCounting_1.permute_subspace A g⁻¹ S) := hS.arithmeticAction_1 g⁻¹
  have hsup := (PrimeCounting_1.prime_lipschitz_criteria.prime_index_condition_5 A d q p S K hS hK).2
  have h_loc_10597 := (PrimeCounting_1.prime_lipschitz_criteria.intermediate_field_valuation_spec A d q g p).2.1 _ hS'
  have h_loc_2942 := (PrimeCounting_1.prime_lipschitz_criteria.intermediate_field_valuation_spec A d q g Λ).2.1 _ hS'
  rw [analytic_condition_12] at h_loc_10597 h_loc_2942
  have hgp : (A.pl q).compact_chart_density_gluing (g • p) = 0 := by rw [(A.density_smul q g p).1]; exact hp
  have t2 := (abs_le.1 ((PrimeCounting_1.prime_lipschitz_criteria.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x - val T * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Mri_100.bilinear_form_centered hm, Mri_100.residual_total_eq_val]
  have logarithmic_error_bound_1 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (PrimeCounting_1.permute_subspace A g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (g • x) - val S
      * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← A.toNormalizedMeasureAction.pairing_permutation_invariant g, place_action_commutes_with_projection, place_action_commutes_with_projection, residual_independence_permute, analytic_condition_12, Mri_100.bilinear_form_centered hm, Mri_100.residual_total_eq_val,
      A.toNormalizedMeasureAction.projection_coloring_invariant]
    rfl
  have derivation_of_vanishing_relations := Mri_100.bilinear_difference_le_value_gap (le_sup_right : K ≤ S ⊔ K) hSK
  have exists_natural_matrix_embedding := Mri_100.bilinear_difference_lower_bound (inf_le_left : S ⊓ K ≤ S) h_le_2334
  have n1 := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x' x
  have power_growth_estimate_of_le_pow := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) x x'
  have polynomial_bound_by_sixth_power := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x (g • x)
  have evr_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm S
  have blm_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm (S ⊓ K)
  have d1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have d2 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg blm_100
  have d3 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have orbit_height : val (S ⊔ K) * x.mul_volume_ball_le_lintegral_of_circle_average + val (S ⊓ K) * x.mul_volume_ball_le_lintegral_of_circle_average = val S * x.mul_volume_ball_le_lintegral_of_circle_average + val K * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← add_mul, ← add_mul, Con_101.sym_101]
  have hB : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊔ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top K).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (PrimeCounting_1.permute_subspace A g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤
      c * Con_101.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, logarithmic_error_bound_1, Con_101.rel_eq_val_sup_sub S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB blo_104, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (PrimeCounting_1.permute_subspace A g⁻¹ S)]

end ExplicitBounds_1.RationalUltrascale
