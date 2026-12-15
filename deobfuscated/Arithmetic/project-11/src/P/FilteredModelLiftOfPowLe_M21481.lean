import P.EqOfCoefficientMapEq_M12257
import P.SingleBound_M55144
import P.PackingModelEstimate_M28830
import P.SetLintegralLeMulOfSubset_M64457
import P.RelativeHeightEqMulHeight_M82554
import P.FinitePlaceWeightEqSumLogNorm_M29253
import P.ArithmeticExpressionNonneg_M84643
import P.AuxiliaryParameterEstimateOfVolumeBoun_M06841
import P.HeightLeLogOfPlaceBound_M33001
import P.HouseProdLe_M05043
import P.LieHomSum_M39781
import P.NumberFieldIndependenceEstimate_M05003
import P.OneMemWeightFiltration_M41457
import P.ParameterSumLeHalfEighthPower_M70515
import P.FinCasesOneEqOne_M62122
import P.FinProdMemWeightFiltrationMul_M98537
import P.ExistsUniformPlaceBound_M17407
import P.UniformCardinalityBoundForPrimeResidue_M51623

namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open PrimeSumEstimates E E.finite_set_log_bound

theorem ideal_complexity_field_bound : number_field_polynomial_bound_68 kappa28_1 :=
  number_field_independence_estimate_1 _ _ _ independence_constant_bound
    (independence_of_finite_set_bound (finite_bound_of_exp_and_log_bounds exists_integral_approximation_1 fueter_polya_integrality_condition_holds))
    (independence_bound_of_field_estimates matrix_independence_1 finite_number_field_statement binary_packing_condition_holds) packing_bound_condition_holds
        pairing_polynomial_classification_holds fueter_polya_integrality_condition_holds

theorem prime_matrix_condition_of_aux (aux : exists_weighted_witt_auxiliary_polynomial) (exists_chart_for_parameter_fiber : prime_independence_condition_1) : auxiliary_matrix_entry_weight_condition :=
  polynomial_matrix_estimate_3 (polynomial_packing_estimate aux exists_chart_for_parameter_fiber polynomial_degree_condition_holds_14 prime_submodule_property
      multivariate_degree_condition_holds
    prime_matrix_rank_estimate prime_matrix_minor_estimate) polynomial_relation_condition_holds_12
        polynomial_coefficient_condition_holds_6
    multivariate_degree_condition_holds

def chart_complexity_majorant : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  chart_complexity_bound (kappa30_1 fun N q d t u => (2 ^ chart_packing_degree_budget N q d t u + 1) * (kappa28_1 N q d t u + 1))

theorem finite_model_independence (alg : auxiliary_matrix_entry_weight_condition) : complex_transform_bound_condition chart_complexity_majorant := by
  refine ideal_independence_estimate _ (height_one_independence_estimate _
      (packing_model_estimate (fun N q d t u hN hd => ?_)
    fueter_polya_condition_holds_2 finite_matrix_condition_70 multivariate_height_condition_holds ideal_complexity_field_bound alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := finite_matrix_condition_70 N q d t u hN hd
  have bound := packing_bound_le_pow_two (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (polynomial_block_index_type N q d) < Fintype.card (auxiliary_variable_index_1 N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : self_pairing_eq_one_of_not_isomorphic N q d t u ≤ 5 * self_pairing_eq_one_of_not_isomorphic N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * self_pairing_eq_one_of_not_isomorphic N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k :=
      sq k ▸ ArithmeticCoefficients.pairing_degree_block_size.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine uniform_parameter_bounds_mono_1 (ArithmeticCoefficients.pairing_degree_block_size.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (uniform_cardinality_bound_for_prime_residue_bound _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem filtered_model_lift_of_pow_le {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : rooted_direction_relation 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem filtered_model_lift_of_pow_bound {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : chart_packing_degree_budget N q d (2 * t + 1) u ≤ 2 ^ y) : rooted_direction_relation 0 y 14 (chart_complexity_majorant N q d t u) := by
  have s := auxiliary_point_field_bound (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := packing_count_estimate (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @nat_bound_of_large_parameter 0 y hy
  have hQ := filtered_model_lift_of_pow_le le_rfl h
  rw [chart_packing_degree_budget] at h
  have hC := filtered_model_lift_of_pow_le (y := y) (s.large_degree_power_bounds scaled_polynomial_bound_le_chart).2 (by omega)
  have hu := filtered_model_lift_of_pow_le (y := y) s.factor_pos_and_le (by omega)
  have hd := filtered_model_lift_of_pow_le (y := y) ((Nat.le_succ d).trans s.degree_le_card_standard_monomials) (by omega)
  have hN' := filtered_model_lift_of_pow_le (y := y) s.period_index_le_exp (by omega)
  have hr := filtered_model_lift_of_pow_le (y := y) s.r_le (by omega)
  have ht := (filtered_model_lift_of_pow_le (y := y) s.le_of_maximal_lie_bound (by omega)).add (c 1)
  exact rooted_direction_relation.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.hei_100 (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem combined_effective_bound_le {n R d t : ℕ} (hn : 2 ≤ n) : combined_effective_bound chart_complexity_majorant kappa34_1
    (kappa33_1 kappa32_1)
    (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1 n R d t ≤ singleBound_1 n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          rooted_direction_relation 0 y 14 (chart_complexity_majorant N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => filtered_model_lift_of_pow_bound h₁ (by omega)
      ((finite_model_size_le hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize chart_complexity_majorant = complex_transform_condition at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @nat_bound_of_large_parameter 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := filtered_model_lift_of_pow_le (y := y) (two n) (by omega)
  have hR := filtered_model_lift_of_pow_le (y := y) (two R) (by omega)
  have ht := filtered_model_lift_of_pow_le (y := y) (two t) (by omega)
  have hd := filtered_model_lift_of_pow_le (y := y) (two d) (by omega)
  have hq := filtered_model_lift_of_pow_le (y := y) (pow R) (by omega)
  have h₂ := filtered_model_lift_of_pow_le (y := y) (pow 2) (by omega)
  have h₄ := filtered_model_lift_of_pow_le (y := y) (pow 4) (by omega)
  have hF := filtered_model_lift_of_pow_le (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).hei_100 (Nat.sub_le _ 1)
  have hX := (hn'.mul (show rooted_direction_relation 0 y 14 _ from le_rfl)).hei_100 sum
  have hM : rooted_direction_relation 0 y 12 (kappa34_1 n R d) := rooted_direction_relation.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := rooted_direction_relation.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (rooted_direction_relation.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem effective_subspace_of_presentation_and_indep (aux : exists_weighted_witt_auxiliary_polynomial) (exists_chart_for_parameter_fiber : prime_independence_condition_1) : effective_subspace_condition_1 :=
  fun n R d t hn K _ _ hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx h₁ h₂ =>
    complex_transform_matrix_estimate (finite_model_independence (prime_matrix_condition_of_aux aux exists_chart_for_parameter_fiber)) absolute_value_condition_holds_4
        number_field_submodule_criterion
    absolute_height_condition_holds_4 kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds eq_of_coefficient_map_eq
    number_field_submodule_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
        kappa_integrality number_field_ideal_condition_holds_1
    n R d t hn K hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (combined_effective_bound_le hn))
      (zero_le_one.trans (number_field_ideal_condition_holds_1.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
