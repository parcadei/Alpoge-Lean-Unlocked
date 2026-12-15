module
public import P.ValuationEstimateOfLocalCoordinates_M45997
public import P.EventuallyAndOfFieldExtensions_M01521
public import P.InvariantFamilyUpdateAddSmul_M21092
import P.EventuallyOneLeScale_M11041
import P.MemPrimeFactorsIff_M08528

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
namespace PrimeMatrixWeight
variable {R : UltrafilterScale} (S : ResidueDerivationData R) {f : ℕ → ℝ}

theorem eventually_le_scale_pow_succ {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.blo_104.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi blo_104
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans blo_104)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans blo_104) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem weighted_sum_le_of_margin (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have exi_138 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.blo_104.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, RealScaleEstimates.eventually_one_le_scale R, exi_138] with i hi blo_104 hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem eventually_lambda_sq_le_tenth_power : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.bounded_basis_of_large_gap, RealScaleEstimates.eventually_one_le_scale R] with i hi blo_104
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem height_error_is_big_o {y} (h : S.SmallRangeSequence y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [eventually_lambda_sq_le_tenth_power S, RealScaleEstimates.eventually_one_le_scale R] with i hi blo_104
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem tendsto_const_div_scale_sq (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (RealScaleEstimates.tendsto_lambda_at_top_1 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_normalized_local_pairing (hP : (PadicComplexValuation.fin P).AffineRelationSystem R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.SubmoduleLimitModel y x.1) {n}
    (hn : S.torus_sequence_condition P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x (S.field_range_le_of_ratios_generate P n))) := by
  refine ((S.filter_of_affine_relations hP).tendsto_of_limit_model x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have exh_100 : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, ResidueDerivationData.theta_torsion_singleton, Finset.sum_singleton]
  exact mul_div_mul_left _ _ exh_100

theorem scaled_local_pairing_formula (hP : (PadicComplexValuation.fin P).AffineRelationSystem R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.SubmoduleLimitModel y x.1)
    (hy' : S.SubmoduleLimitModel y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).exists_fixed_tripotent_of_idempotent (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.exists_alg_closed_valuation_extension (.fin P)).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.filter_of_affine_relations hP).submodule_limit_compatibility z y' hy'
  rw [hν]
  refine (tendsto_normalized_local_pairing hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem exists_common_small_range_bound {y y' : ℕ → S.A.M.F} (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := h.range
  obtain ⟨ρ', extend_pair_index, h_loc_17569⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [weighted_sum_le_of_margin ((hρ.add h_loc_17569).add (RealScaleEstimates.const_is_big_o_tenth_power R 1)),
    eventually_le_scale_pow_succ (height_error_is_big_o h), eventually_le_scale_pow_succ (height_error_is_big_o h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (scaled_pair_sum i).mono (by omega), (extend_pair_index i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem finite_place_coordinate_estimate (x z : S.X) : R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.padic_point_relation (.fin P) x z := by
  have hy := S.rep_limit_model x
  have hy' := S.rep_limit_model z
  have height_bound_scaled_monomial := (ResidueDerivationData.SubmoduleLimitModel.box hy hy').1
  obtain ⟨ρ, hρ⟩ := exists_common_small_range_bound hy.1 hy'.1
  refine ((UltrafilterScale.prime_sequence_coordinate_system (ResidueDerivationData.exists_bounded_integral_approximation hρ)).eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.filter_of_affine_relations hP).surj p
  have mab_100 := hℓ.mono fun i hi => hi.1
  have lim := ((tendsto_normalized_local_pairing hP mab_100 hy hn).add (tendsto_normalized_local_pairing hP mab_100 hy' hn)).sub (tendsto_const_div_scale_sq S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (tendsto_normalized_local_pairing (x := x ⊞ z) hP mab_100 height_bound_scaled_monomial hn) ?_
  filter_upwards [hℓ, hρ, RealScaleEstimates.eventually_one_le_scale R] with i hi hr blo_104
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨exists_map_of_commuting_action, h_loc_5030, ly, h_arg_12282, -⟩ := hr
  have key := S.d.local_gradient_error_le one_pos exists_map_of_commuting_action h_loc_5030 (scale_radius_one_iff.2 ly) (scale_radius_one_iff.2 h_arg_12282) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ blo_104) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem differential_coordinates_prime_weight {σ : Type} [Fintype σ] {Z : σ → prime_residue_family} (int_109 : EquivariantCone.Inv_100 R Z) :
    R.DifferentialCoordinateSystem fun P => S.valuation_estimate_of_local_coordinates.matrix_family_prime_weight_condition (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, hme_102, h_loc_10579⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have encard_bounded_polynomial_pairs_le : R.DifferentialCoordinateSystem fun P => ∀ q ∈ T ×ˢ T, S.valuation_estimate_of_local_coordinates.padic_point_relation (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    UltrafilterScale.DifferentialCoordinateSystem.exists_ball_differentiable_scaled_chart (hme_102.prod hme_102) fun q _ => finite_place_coordinate_estimate (S.K Z q.1) (S.K Z q.2)
  refine (encard_bounded_polynomial_pairs_le.eve_100 UltrafilterScale.exists_local_affine_relation_system).mono fun P ⟨h, hP⟩ => ?_
  exact EquivariantCone.prime_weight_range_of_pairwise S.valuation_estimate_of_local_coordinates hP int_109
    (EquivariantCone.kernel_pair_condition S.valuation_estimate_of_local_coordinates hP int_109 h_loc_10579 fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end PrimeMatrixWeight
end Ari_102.number_field_zeta_condition
