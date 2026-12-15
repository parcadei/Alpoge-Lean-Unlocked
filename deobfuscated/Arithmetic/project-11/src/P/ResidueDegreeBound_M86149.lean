import P.LogQuadraticBound_M72146
import P.SiegelUniformizationOfFamily_M15248
import P.ValuationDataSum_M79075
import P.MatrixFamilyPairingComm_M10674
import P.PairingTopEq_M03773
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ArithmeticAction_M35644
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.ResidueWeightEqSucc_M71103

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem map_preserves_residual_set {F' : Type} [Field F'] (B : NormalizedMeasureAction F') (g : configuration_permutation_subgroup)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top S) = Mri_100.algebraic_independent_of_adjoin_eq_top S := by
  refine Mri_100.ext (funext fun c => ?_)
  rw [NormalizedMeasureAction.action_step, Mri_100.single_step_apply]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem weighted_reciprocal_sum_le_sq {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem valuation_projection_add_1 {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) :
    u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left,
    MetricCone.binary_sum_comm, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem local_integrality_shift_le {A : DenseRationalPlaceSystem} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    isi_100 (y ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation + k := by
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have h₁ : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ 1 := by
    have h₂ := (Mri_100.val_le_total T).trans_eq hm
    rw [← Mri_100.sq_eq_val] at h₂
    nlinarith [matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top T)]
  have h₃ := (Mri_100.size_le_of_bounded_filtration hm (Mri_100.algebraic_independent_of_adjoin_eq_top T)).trans h₁
  rw [← valuation_projection_add_1, Mri_100.filtration_value_smul]
  have h₄ : isi_100 (y.exists_maximal_ideal_of_valuation ⊞₂ (k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) ≤
      isi_100 y.exists_maximal_ideal_of_valuation + isi_100 ((k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) := by
    simpa [MetricCone.isi_100] using MetricCone.dist_translate_scaled_sum y.exists_maximal_ideal_of_valuation ((k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation) 0 0
  rw [gauss_valuation_smul, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace PrimeTestData.WeightedLevelRepresentation
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}
  (V : a.WeightedLevelRepresentation)

private theorem iteration_linear_estimate (h : K.LargeParameterBounds) (k mem_succ_of_bounded_iteration ny : ℝ) (hk₁ : K.number_field_rank_parameter 4 ≤ k)
    (hk₂ : k ≤ 2 * K.number_field_rank_parameter 4) (hnx : mem_succ_of_bounded_iteration ≤ K.Q * K.prime_sum_constant) (hny : ny ≤ mem_succ_of_bounded_iteration + k) :
    K.number_field_rank_parameter 10 * ny +
        (K.Q : ℝ) ^ 11 * K.prime_sum_constant * (K.number_field_rank_parameter 60 + k / (K.Q : ℝ) ^ 15 + K.level.residue_constant_2)
            +
        K.number_field_rank_parameter 40 + 2 * K.number_field_rank_parameter 9 * K.prime_sum_constant + k ^ 2 / 2 +
        K.number_field_rank_parameter 10 * (2 * mem_succ_of_bounded_iteration + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.number_field_rank_parameter 3 := by
  have h_loc_9611 := h.prime_constant_pos
  have hk₀ : 0 ≤ k := (h.log_scale_pos 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.number_field_rank_parameter 60 = K.number_field_rank_parameter 49 := h.pow_mul_log_bound_shift rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.number_field_rank_parameter 19 = K.number_field_rank_parameter 8 := h.pow_mul_log_bound_shift rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.number_field_rank_parameter 19 := by
    rw [div_le_iff₀ (h.q_pow_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.number_field_rank_parameter 19 = K.number_field_rank_parameter 4 := h.pow_mul_log_bound_shift rfl
    linarith
  have e₄ : K.prime_sum_constant * K.level.residue_constant_2 ≤ K.number_field_rank_parameter 60 := by
    rw [LevelParameters.log_bound_eq_prime_sum_div_pow, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 h_loc_9611.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.prime_sum_constant)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.q_pow_pos 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.prime_sum_constant * (2 * K.number_field_rank_parameter 19) =
      2 * K.prime_sum_constant * K.number_field_rank_parameter 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.prime_sum_constant * (K.number_field_rank_parameter 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.residue_constant_2) =
      K.prime_sum_constant * ((K.Q : ℝ) ^ 11 * K.number_field_rank_parameter 60) +
        (K.Q : ℝ) ^ 11 * K.prime_sum_constant * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.prime_sum_constant * K.level.residue_constant_2) := by ring
  have h_loc_12023 := (h.log_scale_pos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny h_loc_12023
  have a₂ := mul_le_mul_of_nonneg_left hnx h_loc_12023
  have a₃ : K.number_field_rank_parameter 10 * (K.Q * K.prime_sum_constant) = K.number_field_rank_parameter 9 * K.prime_sum_constant := by
    rw [← h.mul_log_bound_succ 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.number_field_rank_parameter 60 := by
    rw [LevelParameters.log_bound_eq_prime_sum_div_pow]; gcongr; exact h.one_le_prime_sum_constant
  have c₁ := mul_le_mul_of_nonneg_left (h.hundred_mul_scale_le (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.hundred_mul_scale_le (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.hundred_mul_scale_le (by norm_num : 8 < 9)) h_loc_9611.le
  have c₄ := mul_le_mul_of_nonneg_left (h.hundred_mul_scale_le (by norm_num : 7 < 8)) h_loc_9611.le
  have h_loc_8047 := mul_le_mul_of_nonneg_left (h.hundred_mul_scale_le (by norm_num : 7 < 49)) h_loc_9611.le
  have c₆ := h.hundred_mul_scale_le (show 7 < 40 by norm_num)
  have h_loc_2858 := h.hundred_mul_scale_le (show 7 < 49 by norm_num)
  have h_loc_1473 := h.hundred_mul_scale_le (show 7 < 60 by norm_num)
  have h_loc_12923 : K.number_field_rank_parameter 7 ≤ K.prime_sum_constant * K.number_field_rank_parameter 7 :=
    le_mul_of_one_le_left (h.log_scale_pos 7).le h.one_le_prime_sum_constant
  have p₁ : K.number_field_rank_parameter 4 * K.number_field_rank_parameter 3 = K.number_field_rank_parameter 7 * K.prime_sum_constant :=
    K.log_bound_mul 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.log_scale_pos 3).le
  have h_le_2325 : 0 ≤ K.prime_sum_constant * K.number_field_rank_parameter 7 := mul_nonneg h_loc_9611.le (h.log_scale_pos 7).le
  rw [f₄, e₁]
  linarith

theorem residue_degree_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ)))
    (hx : x.box_parametrization_principle a.weighted_residue_condition) (hw : matrix_list_prod_bound x ≤ K.Q) :
    A.GeneratedSublattice (x.eval V.weighted_residue_subobject) ∧ -d.deg (x.eval V.weighted_residue_subobject) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level a.frame ((N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.weighted_residue_subobject))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : matrix_list_prod_bound x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.hundred_mul_pow_le_pow_1 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((matrix_list_prod_bound x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_loc_15247, exists_weighted_homogeneous_monic_relation, B, hB, h_loc_22551⟩ := PrimeTestData.period_derivation_condition.eval h hs V.weighted_residue_subobject V.normalized_residue_coordinates _ _ x
    (hx.mono fun i hi => (V.period_derivation_of_large_parameters h hs i hi).1) hc
  have hfix := a.residue_condition_eval V.normalized_residue_coordinates x fun i =>
    a.residue_condition_generator i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨h_loc_15247, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.first_scale_nonneg), fun P hP h_loc_24806 E hE => ?_⟩⟩
  · nlinarith [h.base_constant_pos]
  obtain ⟨h_loc_3991, hd⟩ := h_loc_22551 P hP h_loc_24806
  refine ⟨(N : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval fun i => V.normalized_residue_coordinates i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).aeval_preserves_congruence g _ = _
    rw [NormalizedMeasureAction.permutation_smul, map_preserves_residual_set _ g (hfix P hP h_loc_3991 E hE.1 g hg)]
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, DenseRationalPlaceSystem.residual_action_commutes, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [Mri_100.IntegrableFunctions_2.dist_sq_eq_controlled_product]
    exact (hd E hE).trans (weighted_reciprocal_sum_le_sq (by linarith [h.hundred_le_q])
      (by exact_mod_cast hw))

theorem weighted_box_parameter_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).compact_chart_density_gluing p = 0)
    (h_mem_2089 : point_weight_condition K a.q a.Λ a.frame ω p) (hx : x.box_parametrization_principle a.weighted_residue_condition) (hw : matrix_list_prod_bound x ≤ K.Q) :
    PrimeCounting_1.masked_submodule_weight d a.q p (x.eval V.weighted_residue_subobject) ≤
      K.J * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.eval V.weighted_residue_subobject)).exists_maximal_ideal_of_valuation (V.rep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).exists_maximal_ideal_of_valuation +
        K.number_field_rank_parameter 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, hne_103⟩ := V.rep_spec 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.rep_weight_parity 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β))
  generalize V.rep 0 (fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) = y at hrp hnx hne_103 hfin ⊢
  obtain ⟨h_loc_15221, h_loc_24393, h_arg_1688⟩ := V.residue_degree_bound h hs x hx hw
  generalize x.eval V.weighted_residue_subobject = T at h_loc_15221 h_loc_24393 h_arg_1688 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_loc_15566⟩ := h.log_bound_ceil_bounds
  generalize ⌈K.number_field_rank_parameter 4⌉₊ = k at hk₁ hk₂ hk₀ h_loc_15566
  have hQ : 1 ≤ K.Q ^ 10 := h.one_le_scale_pow 10
  have hei_109 : K.level.ArithmeticComplexityBounds y := (hrp.1.differential_condition_of_bound h hQ).low h
  have hind := LevelParameters.residual_independence_and_differential_condition h k h_loc_15221 h_loc_24393 h_loc_15566 hrp.1
  have h_loc_24274 : K.level.ArithmeticComplexityBounds ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := h_mem_2089 y (hrp.mono h (h.log_scale_antitone (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_11661, -, -, h_loc_13884, -⟩ :=
    PrimeConfigurations.prime_condition_of_meromorphic_1 auxiliary_arithmetic_condition_holds residue_bound_1 meromorphic_valuation_condition_2.valuation_norm_condition_holds
  have hπ : 0 ≤ K.π := h.analytic_component_size.1.le
  have hμ := h.first_scale_nonneg
  have h_loc_1870 := h_loc_13884 K.level a.frame y _ _ _ (K.number_field_rank_parameter 60) (10 * K.π) K.μ (hrp.rescaled_level_condition h) le_rfl
    (by push_cast; linarith) (by simp)
  have h_loc_16724 := h_loc_13884 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_arg_1688 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.residue_scale ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.hundred_mul_pow_le_pow (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.one_le_scale_pow_1 9) hμ
    linarith [h.prime_density_constant.2.1]
  have h_loc_20222 := h_loc_13884 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (h_loc_11661 K.level a.frame y _ _ _ _ _ _ h_loc_1870 h_loc_16724 hei_109 h_loc_24274) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.log_scale_pos 60).le (by positivity)) (Real.sqrt_nonneg _)) h_loc_20222
  have h_loc_23798 : k ≤ K.level.unimodular_lift_bound_2 :=
    h_loc_15566.trans ((Nat.le_mul_of_pos_left _ (h.one_le_scale_pow 60)).trans h.low.1)
  have valuation_polynomial_data := integral_filtration_subspace_bound d K.level.uniform_box_bounds_1.box K.level.le_floor_1 h_loc_23798 hfin hei_109.2.1
      h_loc_15221 a.compact_chart_density_gluing hp
    h.scale_j_pos.le (h.log_scale_pos 10).le hdist (hb y) htop hne_103
  have hC : K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) * Real.log (2 * K.level.unimodular_lift_bound_2) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.unimodular_lift_bound_2 := by exact_mod_cast K.level.le_floor_1
    have exh_100 : Real.log (2 * K.level.unimodular_lift_bound_2) ≤ 2 * K.level.unimodular_lift_bound_2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) * Real.log (2 * K.level.unimodular_lift_bound_2)
        ≤ K.level.combined_degree_bound_4 * K.level.unimodular_lift_bound_2 * (2 * K.level.unimodular_lift_bound_2) :=
          mul_le_mul_of_nonneg_left exh_100 (mul_nonneg K.level.uniform_box_bounds_1.nonneg (by linarith))
      _ = 2 * K.level.combined_degree_bound_4 * (K.level.unimodular_lift_bound_2 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.height_margin_inequality
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (iteration_linear_estimate h k _ _ hk₁ hk₂ hnx
    (local_integrality_shift_le y T k)) h.scale_j_pos.le
  have trace_bound_of_entry_bounds : √(8 * (K.level.unimodular_lift_bound_2 : ℝ) * K.level.η) = K.level.residue_constant_2 := rfl
  rw [trace_bound_of_entry_bounds] at valuation_polynomial_data
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end PrimeTestData.WeightedLevelRepresentation

end ExplicitBounds_1.RationalUltrascale
