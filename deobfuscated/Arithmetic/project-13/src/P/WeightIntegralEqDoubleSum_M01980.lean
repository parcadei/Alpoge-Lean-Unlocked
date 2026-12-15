import P.SharpMordellBound_M56630
import P.MatrixActionMemOfMapsLe_M07785
import P.GeneratedSublatticeOfWeightParity_M54562

open scoped NNReal BigOperators

namespace w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteEnumeration_13
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem sum_abs_zsmul_le (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, norm_kronecker_eq_mul a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold number_field_zeta_condition.norm_kronecker_eq_mul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem weight_integral_eq_double_sum (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    paired_integrals_eq_diagonal n κ a = κ * ∑ l ∈ Finset.range n, (norm_kronecker_eq_mul a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (sum_abs_zsmul_le n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem weight_integral_prime_residue_condition_holds : mordell_prime_residue_condition := by
  intro n κ a a' hκ rel_index_eq_map_mul_ker
  simp only [weight_integral_eq_double_sum]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (norm_kronecker_eq_mul a l : ℝ) - norm_kronecker_eq_mul a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (rel_index_eq_map_mul_ker l).1)
  have h1 : ∀ l ∈ Finset.range n, (norm_kronecker_eq_mul a l : ℝ) - norm_kronecker_eq_mul a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (rel_index_eq_map_mul_ker l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((norm_kronecker_eq_mul a l : ℝ) - norm_kronecker_eq_mul a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem modular_congruence_of_prime_reduction (hoff : prime_reduction_condition_1) : modular_congruence_condition := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin s) := hoff F s hs
  have arithmetic_compatibility_of_three_comparisons : F.E.arithmetic_compatibility_of_three_comparisons = k * ρ := by
    simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨DenseRationalPlaceSystem.weight_parity_transform F.E.toData_1 F.E.fin (eventually_bounded_family_relation_of_mem_adjoin s), ?_, ?_, ?_⟩
  · have h := PrimeMatrixConstructions.integral_filtration_at_infty F.E off
    rw [arithmetic_compatibility_of_three_comparisons] at h
    exact h
  · show (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin s)).mul_volume_ball_le_lintegral_of_circle_average = k * y.mul_volume_ball_le_lintegral_of_circle_average
    rw [PrimeMatrixConstructions.projection_weight_eq_sum_1 F.E off]
    have e : ∀ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := fun v => by
      rw [F.scaled_pair_sum v]
      exact NormalizedMeasureAction.projection_coloring_invariant A.toNormalizedMeasureAction (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.log_bound_5 F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.scaled_pair_sum v]
      exact d.degree_invariant_of_weight_parity (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arithmetic_compatibility_of_three_comparisons,
        F.bounded_weight_decomposition] at h
    show d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin s)) ≤ _
    unfold ApproximateRootTranslations.norm_sum_le_homogeneous_card
    push_cast at h ⊢
    linarith

end w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteEnumeration_13
