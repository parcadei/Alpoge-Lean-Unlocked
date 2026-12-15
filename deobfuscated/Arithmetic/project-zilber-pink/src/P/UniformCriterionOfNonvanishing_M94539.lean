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
namespace Ari_102.number_field_zeta_condition.PrimeMatrixWeight
theorem exists_nonnegative_prime_weights {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} (hG : d.prime_measure_condition C) {k : ℕ} (hk : 2 ≤ k)
    (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (off : E.uniform_polynomial_criterion (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (ℓ, 1)) → A.type_a_weight_parity_condition z' → weighted_atlas_transform.is_bounded_integral_filtration z' ρ →
      MetricCone.isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).exists_maximal_ideal_of_valuation ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) * MetricCone.isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))).exists_maximal_ideal_of_valuation -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (ℓ, 1))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using hoff) hz hρ
  have hct := weighted_atlas_transform.matrix_reduction_of_auxiliary_bounds A.mass E.toData_1 hk 1 (by simp) (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := Mri_100.dist_normalize_le_of_zero (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1)))
  rw [Mri_100.filtration_value_smul] at hd
  simp only [padicValInt_self, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (MetricCone.matrix_norm_nonneg (E.exi_113 (0, 1)).exists_maximal_ideal_of_valuation)]

variable {R : UltrafilterScale} {S : ResidueDerivationData R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.PrimeResidueFamilyWitness Z α γ w k N a)

theorem uniform_criterion_of_nonvanishing {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (s, 1)) := by
  refine ⟨by simp [eventually_bounded_family_relation_of_mem_adjoin], fun v h => hs v ?_⟩
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, (F.E i).cast, F.exists_factorial_unit_threshold_of_std, eventually_bounded_family_relation_of_mem_adjoin, cast_int_matrix] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem valuation_log_le_fourth : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * (F.E i).H * (F.E i).arithmetic_compatibility_of_three_comparisons) ≤ R.J i ^ 4 := by
  have blo_104 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (UltrafilterScale.index_tendsto_at_top (R := R))
  have rr := weighted_sum_le_of_margin (((RealScaleEstimates.ceil_add_is_big_o_tenth_power (fun _ => by positivity)
    ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine eventually_le_scale_pow_succ ((IsBigO.fun_sum fun v _ => (height_error_is_big_o ?_).trans blo_104).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.aeval_preserves_congruence (F.g v)).1.1
  filter_upwards [rr, RealScaleEstimates.eventually_one_le_scale R] with i hr blo_104
  have e : ((F.E i).arithmetic_compatibility_of_three_comparisons : ℝ) ≤ R.J i := by simpa [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range] using hr
  have analytic_at_of_local_condition := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).arithmetic_compatibility_of_three_comparisons); push_cast at analytic_at_of_local_condition
  have l1 : Real.log (2 * (F.E i).H * (F.E i).arithmetic_compatibility_of_three_comparisons) ≤ 2 * F.H * R.J i := by
    rw [F.bounded_weight_decomposition]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg analytic_at_of_local_condition, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 analytic_at_of_local_condition (by positivity)]

theorem differential_coordinate_point_condition (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.SubmoduleLimitModel y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (0, 1))) :
    R.DifferentialCoordinateSystem fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.SubmoduleLimitModel y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (P i, 1))) →
      isi_100 x₀ ^ 2 / k - dist (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * isi_100 x₀ ≤
        (S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin P)).ν (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) := by
  choose τ h_le_4907 h_mem_2368 h_loc_21296 using fun i => exists_nonnegative_prime_weights S.hA.submodule_le_of_prime_scale hk (F.E i)
    (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using uniform_criterion_of_nonvanishing F (fun v => (hN v).ne') i)
  have small := R.eventually_le_inv_scale_sq τ (.of_forall h_le_4907) (by
    filter_upwards [valuation_log_le_fourth F] with i hi s using (h_mem_2368 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, mab_100, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have mem_succ_of_bounded_iteration := hy₀.tendsto_scaled_values_of_submodule_limit.2.1
  have derivation_eq_on_transcendence_basis : Tendsto (fun i => dist (F.dou_100 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.tendsto_dist_lift hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (mab_100 i)) (by simp))
    (tendsto_const_nhds.div_atTop (RealScaleEstimates.tendsto_lambda_at_top_1 S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((UltrafilterScale.prime_sequence_coordinate_system small).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy h_loc_22316 => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := h_le_4907 i (ℓ i); positivity) ?_
      (tendsto_const_div_scale_sq S 2)
    filter_upwards [hℓ, weighted_sum_le_of_margin hρ, RealScaleEstimates.eventually_one_le_scale R] with i hi h_loc_7538 blo_104
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [h_le_4907 i (ℓ i), mul_le_mul h_loc_7538 hi.2 (h_le_4907 i (ℓ i)) (by linarith)]
  have left := (((mem_succ_of_bounded_iteration.pow 2).div_const (k : ℝ)).sub (derivation_eq_on_transcendence_basis.mul mem_succ_of_bounded_iteration)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (scaled_local_pairing_formula hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, h_loc_22316, e₀] with i hi hyi he
  have := h_loc_21296 i (ℓ i) (F.dou_100 i) (ρ i)
    (uniform_criterion_of_nonvanishing F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end Ari_102.number_field_zeta_condition.PrimeMatrixWeight
