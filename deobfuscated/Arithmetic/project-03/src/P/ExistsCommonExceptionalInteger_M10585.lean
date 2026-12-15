module

public import P.ExistsThresholdForLogBound_M45441

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.FiniteWeights_8
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {k : ℕ}

structure UniformUnimodularTuple (d : SubspaceDegree A) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  exists_factorial_unit_threshold_of_std : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation = n₀

variable {E : DenseRationalPlaceSystem.IntegralUnimodularTuple A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace UniformUnimodularTuple

theorem mul_vec_eq_derivative_sum (h : UniformUnimodularTuple d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, h.exists_factorial_unit_threshold_of_std]

theorem exists_common_exceptional_integer (h : UniformUnimodularTuple d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.polynomial_expression_bound_map_of_monomials v (eventually_bounded_family_relation_of_mem_adjoin p) = p.1 + (v : ℕ) * p.2 := by simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast, h.exists_factorial_unit_threshold_of_std, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin]
  rw [this]
  positivity

theorem unimodular_tuple_estimate_1 (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (eventually_distance_bound_of_rationality : IsCoprime p.1 p.2) : ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      A.local_exponent_sum_sub_correction p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z 0) +
        k * (ht p * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation + prime_measure_bound C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range eventually_distance_bound_of_rationality (h.exists_common_exceptional_integer h₁ h₂) (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.mul_vec_eq_derivative_sum 0]
  simpa [mul_add] using tail

theorem sum_local_divisor_weight_eq (h : UniformUnimodularTuple d E ρ D₀ n₀) : ∑ v, d.local_divisor_weight (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.log_triv_eq_degree, h.height]
end UniformUnimodularTuple

theorem height_pair_one_right {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem height_pair_one_left {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem max_log_sub_log_abs_eq_zero {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem UniformUnimodularTuple.fin (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))).exists_maximal_ideal_of_valuation ^ 2 - k * (Real.log u * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))).exists_maximal_ideal_of_valuation) +
      d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))) - (k + 1) * D₀ - (k + 1) * prime_measure_bound C (k + 1) ρ E.H ≤
    A.local_exponent_sum_sub_correction u (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.exists_common_exceptional_integer h₁ one_pos)
    (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])).1
  have auxiliary_bound_of_induction := h.unimodular_tuple_estimate_1 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have h_loc_13078 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [height_pair_one_right (by omega)]
      exact max_log_sub_log_abs_eq_zero (by omega) (by rw [h.mul_vec_eq_derivative_sum]; simp)
  rw [h_loc_13078, h.sum_local_divisor_weight_eq, d.log_triv_eq_degree] at main
  rw [height_pair_one_right (by omega)] at main auxiliary_bound_of_induction
  linarith

theorem UniformUnimodularTuple.log_quadratic_bound (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))).exists_maximal_ideal_of_valuation ^ 2 - k * (Real.log u * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))).exists_maximal_ideal_of_valuation) +
      d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) - (k + 1) * D₀ - (k + 1) * prime_measure_bound C (k + 1) ρ E.H ≤
    d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.exists_common_exceptional_integer one_pos h₂)
    (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])).2.2 0 (by rw [h.exists_factorial_unit_threshold_of_std, Matrix.one_fin_two]; simp) (by simp; omega)
  have auxiliary_bound_of_induction := h.unimodular_tuple_estimate_1 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.local_exponent_sum_sub_correction 1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) (E.z 0) = 0 := by
    simpa using DenseRationalPlaceSystem.abs_weighted_bound_le_log one_ne_zero (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) (E.z 0)
  have h_loc_13078 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v wed_100 => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 wed_100).2 (Fin.ext e)
        omega
      rw [height_pair_one_left (by omega)]
      exact max_log_sub_log_abs_eq_zero (by omega) (by rw [h.mul_vec_eq_derivative_sum]; nlinarith)
  rw [h_loc_13078, h.sum_local_divisor_weight_eq, d.log_triv_eq_degree] at main
  rw [height_pair_one_left (by omega)] at main auxiliary_bound_of_induction
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main auxiliary_bound_of_induction
  linarith

end Ari_102.number_field_zeta_condition.FiniteWeights_8
