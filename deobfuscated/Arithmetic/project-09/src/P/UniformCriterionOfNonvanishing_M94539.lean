module

public import P.ExistsSubsetShiftOfNormLe_M59858
public import P.WeightedSumLeOfMargin_M27901
import P.MatrixReductionOfAuxiliaryBounds_M99299
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.EventuallyOneLeScale_M11041
import P.TendstoLogRatioAndDepthNonneg_M96899

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace PrimeMatrixWeight

theorem exists_nonnegative_prime_weights {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} (hG : d.prime_measure_condition C) {k : ℕ} (hk : 2 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k)
    (off : E.uniform_polynomial_criterion (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (ℓ, 1)) → A.type_a_weight_parity_condition z' → weighted_atlas_transform.is_bounded_integral_filtration z' ρ →
      MetricCone.isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).exists_maximal_ideal_of_valuation ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) * MetricCone.isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).exists_maximal_ideal_of_valuation - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (ℓ, 1))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ h_arg_7405 fin int => ?_⟩
  simp only [eventually_bounded_family_relation_of_mem_adjoin, Int.cast_zero, Int.cast_one] at h_arg_7405 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) h_arg_7405 fin int
  have matrix_reduction_of_auxiliary_bounds := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.mass E.toData_1 hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := Mri_100.dist_normalize_le_of_zero (A.pl ℓ).pairing_singleton_eq_integral z' ((k : ℝ≥0)⁻¹ • E.exi_113 (0, 1))
  rw [Mri_100.filtration_value_smul] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_reduction_of_auxiliary_bounds
  linarith [mul_le_mul_of_nonneg_right short (MetricCone.matrix_norm_nonneg (E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation)]

variable {R : UltrafilterScale} {S : ResidueDerivationData R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.PrimeResidueFamilyWitness Z α γ w k N a)

theorem uniform_criterion_of_nonvanishing {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (s, 1)) := by
  refine ⟨fun e => by simpa [eventually_bounded_family_relation_of_mem_adjoin] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).polynomial_expression_bound_map_of_monomials v (eventually_bounded_family_relation_of_mem_adjoin (s, 1)) = (s - N v : ℤ) := by
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, (F.E i).cast, F.exists_factorial_unit_threshold_of_std, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem valuation_log_le_fourth : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * (F.E i).H * (F.E i).arithmetic_compatibility_of_three_comparisons) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UltrafilterScale.index_tendsto_at_top).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((height_error_is_big_o F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.degree_invariant_of_weight_parity _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).arithmetic_compatibility_of_three_comparisons : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := RealScaleEstimates.ceil_add_is_big_o_tenth_power (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left _) 0
    refine .of_bound' ((weighted_sum_le_of_margin (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).arithmetic_compatibility_of_three_comparisons)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).arithmetic_compatibility_of_three_comparisons : ℝ) = (2 * F.H * (F.E i).arithmetic_compatibility_of_three_comparisons : ℕ) := by norm_cast
    rw [F.bounded_weight_decomposition, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine eventually_le_scale_pow_succ (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem differential_coordinate_point_condition (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.SubmoduleLimitModel y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) : R.DifferentialCoordinateSystem fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.SubmoduleLimitModel y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (P i, 1))) →
      isi_100 x₀ ^ 2 / k - dist (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * isi_100 x₀ ≤
        (S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin P)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    exists_nonnegative_prime_weights S.hA.submodule_le_of_prime_scale hk (F.E i) (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using uniform_criterion_of_nonvanishing F (fun v => (hN v).ne') i)
  have small := R.eventually_le_inv_scale_sq τ₀ (.of_forall nonneg) ((valuation_log_le_fourth F).mono fun i hi s => (sum i s).trans hi)
  refine ((UltrafilterScale.prime_sequence_coordinate_system small).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, mab_100, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (isi_100 x₀)) := hy₀.tendsto_scaled_values_of_submodule_limit.2.1
  have field_tower_derivation_property_of_uniformity := (ResidueDerivationData.SubmoduleLimitModel.tendsto_scaled_dist_1 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (RealScaleEstimates.tendsto_lambda_at_top_1 S))
  have left := (((norm.pow 2).div_const k).sub (field_tower_derivation_property_of_uniformity.mul norm)).sub (tendsto_const_div_scale_sq S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (scaled_local_pairing_formula hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, weighted_sum_le_of_margin hρ, RealScaleEstimates.eventually_one_le_scale R] with i ⟨eq, hτ⟩ e e₀ h₁ blo_104
  have main := law i (ℓ i) (F.dou_100 i) (ρ i) (uniform_criterion_of_nonvanishing F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ blo_104 two_ne_zero
  have exi_200 := mul_le_mul_of_nonneg_right ((dist_triangle (F.dou_100 i) (y' i) _).trans (add_le_add le_rfl (mab_100 i)))
    (MetricCone.matrix_norm_nonneg (y₀ i).exists_maximal_ideal_of_valuation)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := MetricCone.isi_100 (y₀ i).exists_maximal_ideal_of_valuation ^ 2 / k -
    (dist (F.dou_100 i) (y' i) + 2) * MetricCone.isi_100 (y₀ i).exists_maximal_ideal_of_valuation - 2) (by linarith) (by positivity))
  ring

end PrimeMatrixWeight
end Ari_102.number_field_zeta_condition
