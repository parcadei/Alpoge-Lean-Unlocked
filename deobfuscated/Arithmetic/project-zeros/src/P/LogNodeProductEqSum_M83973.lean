module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.CyclicShiftEqAdd_M78697
public import P.WittLevelRepresentationBound_M08736
public import P.FiberInvariantAtInfinity_M33027
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem valuation_bound_eq_mul : F.E.arithmetic_compatibility_of_three_comparisons = k * F.local_pair_relation := by
  show ∑ v, F.E.R v = k * F.local_pair_relation
  simp [F.r_eq_of_denominator_ne_zero]

theorem node_evaluation_eq (a : ℕ) (w v : Fin k) : F.E.u v (F.field_range_le_of_ratios_generate a w) = F.u a w v := by
  have h : F.E.exists_factorial_unit_threshold_of_std v 0 0 = 1 ∧ F.E.exists_factorial_unit_threshold_of_std v 0 1 = -F.node v := by
    rw [F.node_value_eq v]; simp [gal_200]
  simp only [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, h.1, h.2, IntegralNodeData.field_range_le_of_ratios_generate, IntegralNodeData.u]
  ring

theorem node_coordinates_coprime (a : ℕ) (w : Fin k) : IsCoprime (F.field_range_le_of_ratios_generate a w).1 (F.field_range_le_of_ratios_generate a w).2 :=
  ⟨1, -F.node w, by simp only [IntegralNodeData.field_range_le_of_ratios_generate]; ring⟩

theorem polynomial_criterion_scaled_node {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [eventually_bounded_family_relation_of_mem_adjoin, IntegralNodeData.field_range_le_of_ratios_generate] at h2
    omega
  · have e : F.E.polynomial_expression_bound_map_of_monomials v (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w)) = ((F.E.u v (F.field_range_le_of_ratios_generate a w) : ℤ) : ℚ) := by
      simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, F.E.cast v, DenseRationalPlaceSystem.IntegralUnimodularTuple.u, eventually_bounded_family_relation_of_mem_adjoin, cast_int_matrix, Matrix.map_apply]
      push_cast
      ring
    rw [e, node_evaluation_eq]
    exact_mod_cast hu w v

theorem adjoint_generation_nonneg {p : ℚ × ℚ} (hp : F.E.uniform_polynomial_criterion p) (e : ℕ) : 0 ≤ F.E.lie_representation_of_adjoint_generation e := by
  rw [← F.E.toData_1.rank_map_eval_eq hp e]
  exact Fin_101.subspace_measure_nonneg_1 _

theorem log_node_product_eq_sum (w : Fin k) :
    F.CompatibleLieEmbedding w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.scaled_ball_mean_le_integral w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [IntegralNodeData.scaled_ball_mean_le_integral, IntegralNodeData.indexed_int_polynomial, Polynomial.eval_prod]
  rw [IntegralNodeData.CompatibleLieEmbedding, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v wed_100
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase wed_100) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem node_value_nonneg (w : Fin k) : 0 ≤ F.CompatibleLieEmbedding w := by
  rw [log_node_product_eq_sum]
  refine Finset.sum_nonneg fun v wed_100 => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase wed_100) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem bounded_basis_of_large_gap {H : ℕ} (hH : 1 ≤ H) (ind_103 : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.CompatibleLieEmbedding w ≤ k * Real.log (2 * H) := by
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [log_node_product_eq_sum]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v wed_100 => ?_
        have eva_108 : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase wed_100) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 eva_108)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [ind_103 w, ind_103 v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem degree_eq_neg_sum_local (d : SubspaceDegree A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.GeneratedSublattice (exists_common_integral_basis (F.E.z v) F.local_pair_relation) := fun v => DenseRationalPlaceSystem.generated_sublattice_product fun i => (F.E.fin v).2 _
  rw [IntegralNodeData.S, d.degree_product_eq_sum hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : weighted_atlas_transform.is_bounded_integral_filtration (F.E.z v) F.local_pair_relation := F.r_eq_of_denominator_ne_zero v ▸ F.E.int v
  rw [com_125.degree_eq_neg_sum_steps d (F.E.fin v) hR, neg_neg, exists_common_integral_basis, d.sum_transform_degree fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.local_pair_relation : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.local_pair_relation : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem exceptional_filtration_step (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) = ∑ n : Fin (k * (2 * F.local_pair_relation)),
      -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))).step ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ))) := by
  rw [com_125.IntegrableFunctions_5.filtration_step_of_adjoined_constants d F.E (node_coordinates_coprime F a w) (polynomial_criterion_scaled_node F ha hu w)]
  have h2 : 2 * F.E.arithmetic_compatibility_of_three_comparisons = k * (2 * F.local_pair_relation) := by rw [valuation_bound_eq_mul]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))).step
      ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.local_pair_relation)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))).step
      ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.local_pair_relation))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.local_pair_relation) - (k * (2 * F.local_pair_relation) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sum_reindex_derivative (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.analytic_independence_of_injective_derivative c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.analytic_independence_of_injective_derivative c n) (fun c => f (F.analytic_independence_of_injective_derivative c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.card_coordinate_fiber_eq_one, one_smul]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1
