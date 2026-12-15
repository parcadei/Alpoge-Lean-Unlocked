module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ExistsModulusApproximationConstants_M54702
public import P.CommonModulusFamilyEstimate_M15549
public import P.FilteredWeightApply_M38689
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.BilinearFormEqZeroOfIndep_M62066
public import P.BoundedParameterSetAtZero_M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularMeasure_9

theorem four_hundred_le_rpow {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le pol_110 hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem negative_power_decay_estimate {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_loc_18456 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (analytic_polynomial_condition_of_special_linear : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  have h_mem_1506 : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_le_5124 : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) h_loc_18456 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have h_le_7587 : 100 ≤ u := le_trans hΘ h_le_5124
  have abv_100 : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [h_mem_1506]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) h_le_5124 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have le_one_sub_inv_mul : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) h_le_7587 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [abv_100] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ analytic_polynomial_condition_of_special_linear (by positivity) (by norm_num)).1 hb'
  have iterate_two_pow_le_ack : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_7587 4
  have h_mem_2364 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [h_mem_1506]
    norm_num
  have integral_polynomial_hypothesis_of_aux_conditions : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have eval_zero_combination_eq_sq : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add adj_101]
      congr 1
      ring
    have h_loc_8826 : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := four_hundred_le_rpow hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos adj_101 _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left h_mem_2364 (Real.rpow_pos_of_pos adj_101 _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add adj_101]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [h_mem_1506]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = T := Real.rpow_one T
    have h_loc_4200 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add adj_101]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add adj_101]
      congr 1
      ring
    have h_loc_8826 : 400 ≤ T ^ ((728 / 729) : ℝ) := four_hundred_le_rpow hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ adj_101.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos adj_101 _).le
    have shifted_commutator_sandwich_eq_zero : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have mul_106 : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [mul_106, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this adj_101
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := shifted_commutator_sandwich_eq_zero.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left h_loc_8826 hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos adj_101 _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end ExtendedRiemannHypothesis_1.Filter.ModularMeasure_9

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_common_modulus_region_bounds (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), 𝓔.Nonempty → Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
      |FiniteIndexData.specialized_height_data (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100) ^ 2 -
          ∑ α : NormalizedWeightCoordinates κ m, profile_comparison sc.n (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α)| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  classical
  obtain ⟨BoundedProjectionData, cs, hs⟩ := exists_modulus_approximation_constants_1 hH
  obtain ⟨ChainMatrixConditions, cf, hf⟩ := ModularMeasure_9.common_modulus_family_estimate_1 hH
  refine ⟨BoundedProjectionData + ChainMatrixConditions, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS 𝓔 eva_108 hinj valuation_range h_mem_1343 h_loc_15062 Q h_ne_zero_368 h_loc_3705 h_le_3344 J
  have h_mem_2445 := hS.mono (C' := BoundedProjectionData) (c' := cs) (by omega) (by omega)
  have h_finite_53 := hS.mono (C' := ChainMatrixConditions) (c' := cf) (by omega) (by omega)
  have h_mem_2178 := hE.mono (c' := cs) (by omega)
  have h_loc_19097 := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, valuation_range * sc.T ^ cs ≤ Q i := fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)
  have hQf : ∀ i, valuation_range * sc.T ^ cf ≤ Q i := fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)
  obtain ⟨e0, he0⟩ := eva_108
  haveI : Nonempty (EquivariantDomainMap 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) (ResidueSums.loc_const ())
  set B' : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => (U o).1 with h_arg_8575
  set X : characteristic_locus → EquivariantDomainMap 𝓔 N := fun o => (U o).2 with h_arg_11934
  have hBX : siegel_uniformization_1 (exi_114 B' X) := hU
  have hB' : siegel_uniformization_1 B' := (uniform_pair_iff.1 hBX).1
  have hX : siegel_uniformization_1 X := (uniform_pair_iff.1 hBX).2.1
  have hind : Indep B' X := (uniform_pair_iff.1 hBX).2.2
  set y := combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100 with h_arg_9944
  set a := y.Y X with h_arg_5419
  set f := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' with h_arg_8850
  set PolarizedPeriodData : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q := fun o => scale_valuation_representation 1 (B' o) (X o) with h_arg_4429
  set b := (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y PolarizedPeriodData with h_arg_11373
  have h_loc_6445 : FiniteIndexData.specialized_height_data y = isi_100 a := FiniteIndexData.siegel_value_eq_of_uniformization y X hX
  have h_loc_11024 : siegel_uniformization_1 PolarizedPeriodData := FiniteIndexData.uniformization_comp_1 padic_coefficient_condition_of_finite (exi_114 B' X) hBX
  have h_loc_19530 : matrix_family_bilinear_form a f = 0 :=
    prime_power_residue_family_condition.ModularMeasure_6.bilinear_form_eq_zero_of_indep_1 hind.symm (mem_polar_cone_of_action_eq_zero (y.mean X hX)) (y.fix X hX) (bounded_parameter_set_of_loc hB'.1)
  have h_loc_6021 := hs w sc g h_mem_2178 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter h_mem_2445 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q hQs h_le_3344 J B' X hBX
  have h_loc_8795 := hf w sc g h_loc_19097 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter h_finite_53 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q hQf h_le_3344 J B' X hBX
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => PolarizedPeriodData ω α)).1 h_loc_11024
  have h_mem_952 : ∀ α, (J α).Y (fun o => PolarizedPeriodData o α) ∈ parameter_fiber_set w.A (fun o => PolarizedPeriodData o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : isi_100 b ^ 2 = ∑ α, isi_100 ((J α).Y fun o => PolarizedPeriodData o α) ^ 2 := by
    rw [← pairing_self_eq_norm_sq]
    simp only [← pairing_self_eq_norm_sq]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.joint_fiber_pairing hBc.2 h_mem_952 h_mem_952
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.exists_small_power_specialization.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) continuous_matrix_eq_2
  have hΘ := hS.hundred_le_theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
  have h_le_3811 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.kappa_le_theta (by linarith) (by positivity) (by linarith)
  have h_loc_6344 : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.ramification_index_pos.le) adj_101.le
  set G := ∑ α : NormalizedWeightCoordinates κ m, profile_comparison sc.n (normalized_ball_weight g i₀ kl linear_approximation_filter α) (normalized_ball_weight g i₀ kl linear_approximation_filter α) with h_arg_5670
  have h_mem_2535 : |isi_100 b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, h_arg_5670, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).abs_sq_sub_profile_le w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right h_le_3811 h_loc_6344
  have h_le_654 : isi_100 b ≤ Θ ^ 4 := ResidueSetMeasure.approximation_family_estimate hE.exists_small_power_specialization hS J PolarizedPeriodData h_loc_11024
  have hf2 : isi_100 f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hB'.1
    rw [siegel_uniformization_1.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
    calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => h_le_3344 α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right h_le_3811 ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have h_le_813 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 := neg_mul_error_bound_le_one sc 5
  have h_le_6985 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := error_bound_nonneg sc 5
  have hA2 : isi_100 (a ⊞₂ f) ^ 2 = isi_100 a ^ 2 + isi_100 f ^ 2 := by
    rw [norm_add_sq_1, h_loc_19530]
    ring
  have submodule_independence : isi_100 (b ⊞₂ f) ^ 2 = isi_100 b ^ 2 + isi_100 f ^ 2 + 2 * matrix_family_bilinear_form b f := norm_add_sq_1 b f
  have hd : |isi_100 (a ⊞₂ f) - isi_100 (b ⊞₂ f)| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5
    exact (abs_dist_sub_le _ _ 0).trans h_loc_6021
  set A := isi_100 (a ⊞₂ f) with h_arg_10272
  set recursive_degree_bound_1 := isi_100 (b ⊞₂ f) with h_arg_13595
  have h_ne_zero_861 : 0 ≤ A := matrix_norm_nonneg _
  have h_le_2639 : 0 ≤ recursive_degree_bound_1 := matrix_norm_nonneg _
  have hAB : |A ^ 2 - recursive_degree_bound_1 ^ 2| ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (2 * recursive_degree_bound_1 + 1) := by
    have h1 : A ^ 2 - recursive_degree_bound_1 ^ 2 = (A - recursive_degree_bound_1) * (A + recursive_degree_bound_1) := by ring
    have h_loc_241 : A ≤ recursive_degree_bound_1 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + recursive_degree_bound_1)]
    calc |A - recursive_degree_bound_1| * (A + recursive_degree_bound_1) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (A + recursive_degree_bound_1) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (2 * recursive_degree_bound_1 + 1) := mul_le_mul_of_nonneg_left (by linarith) h_le_6985
  have h_le_4876 : recursive_degree_bound_1 ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [submodule_independence]
    have h1 : isi_100 b ^ 2 ≤ Θ ^ 8 :=
      calc isi_100 b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg b) h_le_654 2
        _ = Θ ^ 8 := by ring
    have h2 : matrix_family_bilinear_form b f ≤ 1 := le_trans (le_abs_self _) (h_loc_8795.trans h_le_813)
    linarith
  have h_loc_18456 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.theta_pow_le_scale
  have h_loc_12195 := ModularMeasure_9.negative_power_decay_estimate continuous_matrix_eq_2 hΘ h_loc_18456 sc.ramification_index_pos.le hE.exists_small_power_specialization.2.2 h_le_2639 h_le_4876
  have key : isi_100 a ^ 2 - G = (A ^ 2 - recursive_degree_bound_1 ^ 2) + 2 * matrix_family_bilinear_form b f + (isi_100 b ^ 2 - G) := by
    rw [hA2, submodule_independence]
    ring
  rw [h_loc_6445, key]
  have h3 := abs_add_three (A ^ 2 - recursive_degree_bound_1 ^ 2) (2 * matrix_family_bilinear_form b f) (isi_100 b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB h_loc_8795
  nlinarith

end ExtendedRiemannHypothesis_1.Filter
