module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensity_4

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem generators_add_eq_box (k k' : ℕ →₀ ℤ) : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (k + k') = Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k + Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k' := by
  funext x
  unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem prime_power_to_lp (k : ℕ →₀ ℤ) : (X.sq_box_card_le_pow k).up = X.C.norm_kronecker_eq_mul ((X.linear_fraction_generators_structure k).mem.toLp (Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials k)) := rfl

theorem box_lift_add (k k' : ℕ →₀ ℤ) : (X.sq_box_card_le_pow (k + k')).up = (X.sq_box_card_le_pow k).up ⊞₂ (X.sq_box_card_le_pow k').up := by
  rw [prime_power_to_lp, prime_power_to_lp, prime_power_to_lp, ← X.C.second_derivative_add, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (generators_add_eq_box k k') x)

theorem box_zero_up : (X.sq_box_card_le_pow 0).up = 0 := by
  have h0 : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.linear_fraction_generators_structure 0).mem
  rw [prime_power_to_lp, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.zero_backward_orbit]

theorem box_single_up (l n : ℕ) :
    (X.sq_box_card_le_pow (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have coefficient_linear_map_3 : Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials (Finsupp.single l 1) := by
    funext x
    unfold Ari_102.Pri_101.polynomial_expression_bound_map_of_monomials
    simp [Finsupp.sum_single_index]
  rw [prime_power_to_lp, MemLp.toLp_congr _ ((X.linear_fraction_generators_structure (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun coefficient_linear_map_3 x),
    MemLp.toLp_const_smul _ (X.linear_fraction_generators_structure (Finsupp.single l 1)).mem, X.C.kronecker_norm_nonneg_smul, ← prime_power_to_lp,
    show X.sq_box_card_le_pow (Finsupp.single l 1) = X.padic_value_prime_zpow l from rfl, X.padic_value_prime_zpow_up]

theorem lie_equations_linearized_chart {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.sq_box_card_le_pow k).up = prime_power_fiber_scaling_finset_sum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have hL : ∀ L : List ℕ, (X.sq_box_card_le_pow (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact box_zero_up X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [box_lift_add, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, box_single_up]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold prime_power_fiber_scaling_finset_sum
  conv_lhs => rw [hk']
  exact hL _

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensity_4
