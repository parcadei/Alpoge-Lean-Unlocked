module

public import P.LogNodeProductEqSum_M83973
public import P.TransformedMatrixEntry_M08618
public import P.ExistsIntegralLiftOfInteger_M05366
public import P.ExistsLocalDegreeWeights_M83717

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone ExtendedRiemannHypothesis_1.AdicLiftingConditions

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem log_node_product {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.polynomial_coordinate_weight a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
        Real.log |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℝ)| -
      ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
      |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.analytic_independence_of_injective_derivative c n) ≠ F.node (F.analytic_independence_of_injective_derivative c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold IntegralNodeData.polynomial_coordinate_weight
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem weighted_node_log_bound (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.local_pair_relation))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log a +
        F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
          Real.log |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| * F.exists_integral_lift_of_integer v n ≤
      F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log (F.polynomial_coordinate_weight a c n) +
        A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) := by
  have he1 : 1 ≤ k * (2 * F.local_pair_relation) - (n : ℕ) := by have := n.2; omega
  have intertwine_transformed_operator : k * (2 * F.local_pair_relation) - (n : ℕ) ≤ 2 * F.E.arithmetic_compatibility_of_three_comparisons :=
    calc k * (2 * F.local_pair_relation) - (n : ℕ) ≤ k * (2 * F.local_pair_relation) := Nat.sub_le _ _
      _ = 2 * F.E.arithmetic_compatibility_of_three_comparisons := by rw [valuation_bound_eq_mul]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := exists_local_degree_weights d F.E (node_coordinates_coprime F a (F.analytic_independence_of_injective_derivative c n))
    (polynomial_criterion_scaled_node F ha hu (F.analytic_independence_of_injective_derivative c n)) he1 intertwine_transformed_operator
  have hρ : (F.E.model_at_level (k * (2 * F.local_pair_relation) - n)).exi_111 = F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) :=
    F.E.toData_1.polynomial_rank_eq _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have h_le_1258 : ∀ v, ((2 * F.local_pair_relation : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) - F.exists_integral_lift_of_integer v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.r_eq_of_denominator_ne_zero v, hρ] at h
    simp only [IntegralNodeData.exists_integral_lift_of_integer]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| *
      (((2 * F.local_pair_relation : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) - F.exists_integral_lift_of_integer v n) ≤
      A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_le_1258 v) (hlu v)) ?_
    simpa only [node_evaluation_eq] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| *
      (((2 * F.local_pair_relation : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) - F.exists_integral_lift_of_integer v n) =
      ((2 * F.local_pair_relation : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| * F.exists_integral_lift_of_integer v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [log_node_product F ha hu c n]
  rw [hsplit] at hsum
  linarith

def polynomial_row_weight (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * F.CompatibleLieEmbedding w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.exists_integral_lift_of_integer v n

theorem log_term_le_weighted_log_product (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.local_pair_relation))) :
    polynomial_row_weight F a n (F.analytic_independence_of_injective_derivative c n) ≤
      F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log (F.polynomial_coordinate_weight a c n) +
        A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) := by
  have height_bihomogeneous_le := weighted_node_log_bound F d ha hu c n
  set w := F.analytic_independence_of_injective_derivative c n with hw
  have h_lt_505 : 0 ≤ F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) := adjoint_generation_nonneg F (polynomial_criterion_scaled_node F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.CompatibleLieEmbedding w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ w),
      Real.log |((F.node w - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℝ)| := by
    rw [log_node_product_eq_sum, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.analytic_independence_of_injective_derivative c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have eva_108 : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 eva_108))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ w)).filter (fun m => F.analytic_independence_of_injective_derivative c m = y)).card =
        ((Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.card_node_visits_ge c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.exists_integral_lift_of_integer v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.exists_integral_lift_of_integer v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [IntegralNodeData.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v wed_100 =>
      mul_le_mul_of_nonneg_right (F.log_abs_entry_le ha (Finset.ne_of_mem_erase wed_100).symm) (F.integral_lift_nonneg v n)
  have hi' := mul_le_mul_of_nonneg_left hi h_lt_505
  unfold polynomial_row_weight
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ExponentialEstimates_1
