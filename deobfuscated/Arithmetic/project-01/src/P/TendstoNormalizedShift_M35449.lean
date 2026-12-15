module

public import P.SumLogBlockBoundsLe_M10802
import P.InvariantFamilyOfCoefficientBounds_M46329
import P.ExistsFixedTripotentOfIdempotent_M43079
import P.EventuallyOneLeScale_M11041
import P.NormKroneckerEqMul_M07387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem group_factorization_step_bound {y y' : Mri_100 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.disjoint_average_norm_dist_bounds (y.step a)) (v.T.exists_group_factorization (g * q) (v.disjoint_average_norm_dist_bounds (y'.step (a - g))))).toReal ≤
      dist (v.filtration_point (q • y)) (v.filtration_point (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := ExtendedNonnegativeReals.group_factorization_step_bound v (Mri_100.finite_range_step_smul hy q) (Mri_100.finite_range_step_smul hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [Mri_100.smul_step_bounds hq, Mri_100.smul_step_bounds hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end Ari_102.Place_1

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

private theorem log_weighted_cauchy_schwarz {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : ultrametric_theta_torsion_criterion m, PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : ultrametric_theta_torsion_criterion m, PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : ultrametric_theta_torsion_criterion m, PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (PrimeMetricCones.eigenvalue_bound_pos ℓ) (PrimeMetricCones.valuation_coe_pos_of_ne_zero ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (PrimeMetricCones.eigenvalue_bound_pos ℓ) (PrimeMetricCones.valuation_coe_pos_of_ne_zero ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(PrimeMetricCones.valuation_coe_pos_of_ne_zero ℓ).ne']
  rw [PrimeMetricCones.sum_prime_weights_mul_multiplicity hm, one_mul, Finset.sum_coe_sort (ultrametric_theta_torsion_criterion m) fun ℓ => PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ * d ℓ,
    Finset.sum_coe_sort (ultrametric_theta_torsion_criterion m) fun ℓ => PrimeMetricCones.exists_integral_eigenvalue_bound m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [PrimeMetricCones.exists_integral_eigenvalue_bound, div_mul_eq_mul_div]
  · rw [PrimeMetricCones.exists_integral_eigenvalue_bound]
    ring

private theorem log_prime_distance_bound (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.subobject_comparison_value m φ (w.exists_maximal_ideal_of_valuation.step a) (w'.exists_maximal_ideal_of_valuation.step (a - φ)) ≤ ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ *
      dist ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (PrimeMetricCones.valuation_coe_pos_of_ne_zero ⟨ℓ, hℓ⟩).ne'
  rw [Place_1.exists_fixed_tripotent_of_idempotent, Place_1.exists_fixed_tripotent_of_idempotent, Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, S.A.pointwise_eq, S.A.pointwise_eq]
  exact (S.A.pl ℓ).group_factorization_step_bound (Mri_100.finite_range_scaled_steps hw _) (Mri_100.finite_range_scaled_steps hw' _) hq a hφ

private theorem SubmoduleLimitModel.sum_abs_coeff_step_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valuation_estimate_of_local_coordinates.ν (.fin u) x = S.valuation_estimate_of_local_coordinates.ν (.fin u) x') (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1) (b : ℝ) :
    S.sum_nat_abs_coeff_le u g (fun i => (y i).exists_maximal_ideal_of_valuation.step (b * S.lam i)) (fun i => (y' i).exists_maximal_ideal_of_valuation.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨norm_sq_mul_pow_le_sum_of_squares, pt⟩ := (S.filter_of_affine_relations hu).submodule_limit_compatibility x y h
  obtain ⟨exists_uniform_period_bound_1, exists_specialization_aeval_ne_zero⟩ := (S.filter_of_affine_relations hu).submodule_limit_compatibility x' y' h'
  have small := (S.filter_of_affine_relations hu).dist_eq_sqrt_sum_sq _ _ norm_sq_mul_pow_le_sum_of_squares exists_uniform_period_bound_1
  rw [← pt, ← exists_specialization_aeval_ne_zero, show (S.exists_alg_closed_valuation_extension (.fin u)).ν x = (S.exists_alg_closed_valuation_extension (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_log_ratio_and_nonneg.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_normalized_coefficient_sum hu hg _ _) lim ?_
  filter_upwards [hu.1, RealScaleEstimates.eventually_one_le_scale_1 S, RealScaleEstimates.eventually_one_le_scale R] with i hm hl blo_104
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (log_prime_distance_bound (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (log_weighted_cauchy_schwarz hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [torus_coordinate_gap, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem SubmoduleLimitModel.tendsto_normalized_shift (h : S.SubmoduleLimitModel y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mul_volume_ball_le_lintegral_of_circle_average) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((RealScaleEstimates.eventually_one_le_scale_1 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem valuation_step_comparison {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valuation_estimate_of_local_coordinates.ν (.fin u) x = S.valuation_estimate_of_local_coordinates.ν (.fin u) x') (h : S.exists_multiple_of_eigenvalue_mem T ≤ (S.exists_map_of_aeval_eq_zero_iff x).step β)
    (h' : (S.exists_map_of_aeval_eq_zero_iff x').step (β - g) ≤ S.exists_multiple_of_eigenvalue_mem T') : S.sum_nat_abs_coeff_le u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.sum_nat_abs_coeff_le u g T T' ≤
      (PadicComplexValuation.fin u).depth R * g * (val ((S.exists_map_of_aeval_eq_zero_iff x').step b) - val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g))) := fun b hb => by
    have rep := S.rep_limit_model x
    have sum_coeff_smul_monomial_eq_aeval := S.rep_limit_model x'
    have mid := rep.sum_abs_coeff_step_bound hu hg e sum_coeff_smul_monomial_eq_aeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.IteratedIdealBounds := fun i => (S.rep x i).exists_maximal_ideal_of_valuation.step ((b + g) * S.lam i)
    set U' : S.IteratedIdealBounds := fun i => (S.rep x' i).exists_maximal_ideal_of_valuation.step (b * S.lam i)
    have low : S.exists_multiple_of_eigenvalue_mem T ≤ S.exists_multiple_of_eigenvalue_mem U := h.trans (rep.filtration_step_le_component_sum (rep.tendsto_normalized_shift (b + g)) (by linarith))
    have high : S.exists_multiple_of_eigenvalue_mem U' ≤ (S.exists_map_of_aeval_eq_zero_iff x').step b := sum_coeff_smul_monomial_eq_aeval.step_le_initial_term (sum_coeff_smul_monomial_eq_aeval.tendsto_normalized_shift b) le_rfl
    have first := exponential_scale_bound hu hg T U
    rw [ree_100 low, mul_zero] at first
    have tail : rel (S.exists_multiple_of_eigenvalue_mem U') (S.exists_multiple_of_eigenvalue_mem T') ≤ val ((S.exists_map_of_aeval_eq_zero_iff x').step b) - val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g)) := by
      refine ((rel_monotone_left high _).trans (rel_antitone_right_1 _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.exists_map_of_aeval_eq_zero_iff x').anti hb.le)]
    have last := (exponential_scale_bound hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_log_ratio_and_nonneg.2 hg))
    linarith [coefficient_bound_triangle hu hg T U T', coefficient_bound_triangle hu hg U U' T']
  have lim := ((Mri_100.tendsto_step_val_left (S.exists_map_of_aeval_eq_zero_iff x') (β - g)).sub_const (val ((S.exists_map_of_aeval_eq_zero_iff x').step (β - g)))).const_mul
    ((PadicComplexValuation.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
