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

private theorem weighted_pairing_one_eq_zero (y z : A.M.F) : A.local_exponent_sum_sub_correction 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.prime_shift_pairing ℓ 1 y z = 0 := fun ℓ => by
    simp only [DenseRationalPlaceSystem.prime_shift_pairing, padicValInt.one, Nat.cast_zero, MetricCone.nnreal_zero_smul, Place_1.valuation_transform_zero, Place_1.base_value_eq_zero,
      mul_zero]
  simp only [DenseRationalPlaceSystem.local_exponent_sum_sub_correction, h0, finsum_zero]

namespace UniformUnimodularTuple

theorem mul_vec_eq_derivative_sum (h : UniformUnimodularTuple d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, h.exists_factorial_unit_threshold_of_std v]

theorem exists_common_exceptional_integer (h : UniformUnimodularTuple d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, h.exists_factorial_unit_threshold_of_std v, eventually_bounded_family_relation_of_mem_adjoin] using hq.ne'

theorem unimodular_tuple_estimate_1 (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (eventually_distance_bound_of_rationality : IsCoprime p.1 p.2) : ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      A.local_exponent_sum_sub_correction p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z 0) +
        k * (ht p * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation + prime_measure_bound C (k + 1) ρ E.H) := by
  obtain ⟨-, theta_addition_condition_of_plane_curve, -⟩ := hF E ρ p (.triv A) h.range eventually_distance_bound_of_rationality (h.exists_common_exceptional_integer h₁ h₂) (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.mul_vec_eq_derivative_sum 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (theta_addition_condition_of_plane_curve v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem sum_local_divisor_weight_eq (h : UniformUnimodularTuple d E ρ D₀ n₀) : ∑ v, d.local_divisor_weight (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.log_triv_eq_degree, h.height]
end UniformUnimodularTuple

theorem height_pair_one_right {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem height_pair_one_left {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem max_log_sub_log_abs_eq_zero {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem UniformUnimodularTuple.fin (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))).exists_maximal_ideal_of_valuation ^ 2 - k * (Real.log u * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))).exists_maximal_ideal_of_valuation) +
      d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))) - (k + 1) * D₀ - (k + 1) * prime_measure_bound C (k + 1) ρ E.H ≤
    A.local_exponent_sum_sub_correction u (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have eventually_distance_bound_of_rationality : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range eventually_distance_bound_of_rationality (h.exists_common_exceptional_integer h₁ one_pos)
    (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])
  have up := h.unimodular_tuple_estimate_1 hF h₁ one_pos eventually_distance_bound_of_rationality
  have h_loc_13078 : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [height_pair_one_right hu1, h.mul_vec_eq_derivative_sum]
      exact max_log_sub_log_abs_eq_zero hu1 (by simp)
  rw [h_loc_13078, h.sum_local_divisor_weight_eq, d.log_triv_eq_degree, height_pair_one_right hu1] at low
  rw [height_pair_one_right hu1] at up
  linarith

theorem UniformUnimodularTuple.log_quadratic_bound (h : UniformUnimodularTuple d E ρ D₀ n₀) (hF : d.prime_measure_condition_4 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))).exists_maximal_ideal_of_valuation ^ 2 - k * (Real.log u * n₀ * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))).exists_maximal_ideal_of_valuation) +
      d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) - (k + 1) * D₀ - (k + 1) * prime_measure_bound C (k + 1) ρ E.H ≤
    d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have eventually_distance_bound_of_rationality : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have symmetric_shear_conjugation : E.exists_factorial_unit_threshold_of_std 0 = 1 := by rw [h.exists_factorial_unit_threshold_of_std, Matrix.one_fin_two]; simp
  obtain ⟨-, -, local_derivative⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range eventually_distance_bound_of_rationality (h.exists_common_exceptional_integer one_pos h₂)
    (by simp [DenseRationalPlaceSystem.LocalDivisorSpaces.triv])
  have low := local_derivative 0 symmetric_shear_conjugation (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.unimodular_tuple_estimate_1 hF one_pos h₂ eventually_distance_bound_of_rationality
  have h_loc_13078 : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v wed_100 => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 wed_100).2 (Fin.ext (by simp [e]))
        omega
      rw [height_pair_one_left hu1, h.mul_vec_eq_derivative_sum]
      exact max_log_sub_log_abs_eq_zero hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [h_loc_13078, h.sum_local_divisor_weight_eq, d.log_triv_eq_degree, height_pair_one_left hu1, x] at low
  rw [height_pair_one_left hu1, weighted_pairing_one_eq_zero] at up
  linarith

end Ari_102.number_field_zeta_condition.FiniteWeights_8
