module

public import P.SumAnalyticIndexReindex_M21409
public import P.SumSqByParts_M32311
public import P.LogBoundOfLeSq_M50105
public import P.ValuationBoundEqMul_M30637
public import P.LocalScalarActionBound_M92799
public import P.ValuationDerivationChangeLe_M02345

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1

namespace IntegralNodeData

set_option maxHeartbeats 800000 in
theorem degree_le_sum_local : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (F : IntegralNodeData A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.monodromy_comparison_condition + 1 / 2 * ∑ v, F.CompatibleLieEmbedding v * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 -
          A.local_component_lifting F.lie_coordinate_transform F.S + C * k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.local_pair_relation : ℕ) * Real.log (2 * a * H * k * (2 * F.local_pair_relation : ℕ)) := by
  obtain ⟨prime_weight_condition_4, hG⟩ := coordinate_pair_row_degree
  refine ⟨max prime_weight_condition_4 0 + 5, fun A d k F a H ha hH ind_103 hu => ?_⟩
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := F.two_le
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_le_3234 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have h_le_3519 : 1 ≤ F.local_pair_relation := F.one_le_pair_relation
  obtain ⟨wei_121⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := polynomial_criterion_scaled_node F ha hu wei_121
  have h_le_5329 : eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a wei_121) ≠ 0 := hp0.1
  have h_le_3798 := F.E.toData_1.fiber_value_eq_of_criterion hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log 4 +
      prime_weight_condition_4 * (k * (2 * F.local_pair_relation) : ℕ) * Real.log (2 * (k * (2 * F.local_pair_relation) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.local_component_lifting F.lie_coordinate_transform F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.local_pair_relation),
        ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)),
      -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)))).step ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.local_pair_relation)), polynomial_row_weight F a n (F.analytic_independence_of_injective_derivative c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have is_unit_of_matrix_base_change : ∑ n : Fin (k * (2 * F.local_pair_relation)), d.deg ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.local_pair_relation)), d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)))).step
          ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.map_coordinate_pair_row ha hu c n).1]
    rw [is_unit_of_matrix_base_change, F.sum_tor_coordinate_rows d ha hu c, degree_eq_neg_sum_local F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.local_pair_relation)), polynomial_row_weight F a n (F.analytic_independence_of_injective_derivative c n) ≤ ∑ n : Fin (k * (2 * F.local_pair_relation)),
        (F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) * Real.log (F.polynomial_coordinate_weight a c n) +
          A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) ((k * (2 * F.local_pair_relation)) - n)) (F.E.map_111 ((k * (2 * F.local_pair_relation)) - n))) :=
      Finset.sum_le_sum fun n _ => log_term_le_weighted_log_product F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.local_pair_relation)), polynomial_row_weight F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_analytic_index_reindex F (k * (2 * F.local_pair_relation)) (fun n w => polynomial_row_weight F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.local_pair_relation)), -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)))).step
        ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) :=
      (sum_analytic_index_reindex F (k * (2 * F.local_pair_relation)) (fun n w => -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))).step
        ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (exceptional_filtration_step F d ha hu w).symm)
    linarith
  rw [sum_compatible_embedding_identity F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = isi_100 ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a wei_121))).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have first_period_eq := F.adjoint_generation_shift hp0
  have hM1 := F.valuation_sq_div_bound hp0
  have hM2 := F.adjoint_multiple_reflection hp0
  rw [← hy] at first_period_eq hM1 hM2
  have h_subset_119 := F.local_scalar_action_bound h_le_5329
  rw [h_le_3798, ← hy] at h_subset_119
  have hip : ∀ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤ isi_100 (F.bounded_complexity_polynomial_locus v) * y ∧
      matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) ≤
        (2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ) := fun v => by
    have h := F.exceptional_set_pairing_bound v h_le_5329
    rw [h_le_3798, ← hy] at h
    exact h
  have h_loc_23580 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' matrix_comparison_of_local_data.ne', Real.log_exp]
  have coefficient_norm_4 : 1 ≤ Real.log (Real.exp 1 * k) := by rw [h_loc_23580]; linarith [Real.log_nonneg val_151]
  have h_ne_zero_472 : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n := fun v =>
    Finset.sum_nonneg fun n _ => F.integral_lift_nonneg v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n -
      ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) ≤
      (k : ℝ) / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + 2 * k * (2 * F.local_pair_relation : ℕ) := fun v => by
    have h1 := F.node_scalar_action_bound v
    have h2 := (hip v).1
    have q : isi_100 (F.bounded_complexity_polynomial_locus v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * isi_100 (F.bounded_complexity_polynomial_locus v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 - (isi_100 (F.bounded_complexity_polynomial_locus v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * isi_100 (F.bounded_complexity_polynomial_locus v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have h_loc_10308 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.CompatibleLieEmbedding v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, log_node_product_eq_sum]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have wed_100 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n -
      F.CompatibleLieEmbedding v * ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) ≤
      ((k : ℝ) - 1) * Real.log a * matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) +
        F.CompatibleLieEmbedding v * ((k : ℝ) / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + 2 * k * (2 * F.local_pair_relation : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ)) := fun v => by
    rw [h_loc_10308 v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n ≤
        ((k : ℝ) - 1) * Real.log a * matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) :=
      mul_le_mul_of_nonneg_left (F.node_scalar_action_bound v) (mul_nonneg (by linarith) h_le_3234)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ)) :=
      mul_le_mul (F.sum_inv_node_dist_le_log v) ((F.node_scalar_action_bound v).trans (hip v).2) (h_ne_zero_472 v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (node_value_nonneg F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => wed_100 v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n -
      F.CompatibleLieEmbedding v * ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.local_pair_relation)), F.exists_integral_lift_of_integer v n -
      (∑ v, F.CompatibleLieEmbedding v) * ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.CompatibleLieEmbedding v * ((k : ℝ) / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + 2 * k * (2 * F.local_pair_relation : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.CompatibleLieEmbedding v * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + 2 * k * (2 * F.local_pair_relation : ℕ) * ∑ v, F.CompatibleLieEmbedding v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have matrix_submodule_bound_combined : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, matrix_submodule_bound_combined, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.local_pair_relation), ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j)) ≤
      1 / 2 * ∑ v, isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + k * F.local_pair_relation := by
    calc _ ≤ ∑ v, (1 / 2 * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + (F.local_pair_relation : ℝ)) :=
          Finset.sum_le_sum fun v _ => truncated_sum_le_half_square_add_radius (F.r_eq_of_denominator_ne_zero v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have h_loc_3096 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX h_le_3234) matrix_comparison_of_local_data.le
  have hSE : ∑ n : Fin (k * (2 * F.local_pair_relation)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) =
      ∑ n : Fin (k * (2 * F.local_pair_relation)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) -
      ∑ n : Fin (k * (2 * F.local_pair_relation)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have h_le_5216 : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.local_pair_relation)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.local_pair_relation)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h matrix_comparison_of_local_data.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_le_3234
    linarith
  have h_loc_12985 : (k : ℝ) * (Real.log a * F.monodromy_comparison_condition) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2) := by
    rw [h_subset_119]
    field_simp
  have special_linear : ∑ v, F.CompatibleLieEmbedding v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.CompatibleLieEmbedding v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => bounded_basis_of_large_gap F hH ind_103 v
      _ = _ := by simp
  have h_loc_8860 := mul_le_mul_of_nonneg_left (valuation_derivation_change_le prime_weight_condition_4 (by omega : 1 ≤ k) h_le_3519 ha hH special_linear) matrix_comparison_of_local_data.le
  rw [one_div, inv_mul_le_iff₀ matrix_comparison_of_local_data]
  have scalar_tower_submodule_bound : ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.local_pair_relation)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, matrix_family_bilinear_form (F.bounded_complexity_polynomial_locus v) ((F.E.exi_107.exi_113 ((F.node v : ℚ), 1)).represents_ultralimit_scalar_action F.E.arithmetic_compatibility_of_three_comparisons) +
        ((k : ℝ) / 2 * ∑ v, F.CompatibleLieEmbedding v * isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + 2 * k * (2 * F.local_pair_relation : ℕ) * ∑ v, F.CompatibleLieEmbedding v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.local_pair_relation : ℕ) * ((k * (2 * F.local_pair_relation)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have differential_mem_sup : (k : ℝ) * K0 ≤ k * (k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log 4 +
      prime_weight_condition_4 * (k * (2 * F.local_pair_relation) : ℕ) * Real.log (2 * (k * (2 * F.local_pair_relation) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.local_component_lifting F.lie_coordinate_transform F.S + k * (Real.log a * (1 / 2 * ∑ v, isi_100 (F.bounded_complexity_polynomial_locus v) ^ 2 + k * F.local_pair_relation)) := by
    rw [hK0]; linarith only [h_loc_3096]
  linarith only [scalar_tower_submodule_bound, differential_mem_sup, h_le_5216, h_loc_12985, h_loc_8860]

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
