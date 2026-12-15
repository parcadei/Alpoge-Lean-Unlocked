module

public import P.LiftMatrixTupleSubspace_M57892
public import P.BinaryMonomialAtInfinity_M56977

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis PolynomialLinearAlgebra

theorem exists_block_matrix_extension {A : DenseRationalPlaceSystem} {k : ℕ} (hk : 1 ≤ k) (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ ConvexEquivariantParametrization : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective ConvexEquivariantParametrization.mulVec ∧
      rational_matrix_height_bound (cast_int_matrix ℚ ConvexEquivariantParametrization) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix ConvexEquivariantParametrization (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n e)
        (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨block_index_matrix E s e, block_index_matrix_mul_vec_injective E h₀ he, block_index_matrix_height_bound E hk he, weighted_derivative_subspace E h₀ hW n he⟩

theorem map_rational_binary_monomial_row {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) =
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) e) (unimodular_tuple_subspace E s n e) := by
  have he0 : 0 < e := by omega
  have lie_103 : 0 < e + ∑ v, s v := by omega
  have hc := lift_polynomial_coeff_zero_ne_zero E h₀ (s := s)
  apply le_antisymm
  · rw [← weighted_derivative_subspace E h₀ hW n he, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, int_102.Sub.ring_map_comp_compatible, int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro z hz
    rw [int_102.Sub.mem_sum_index_submodule_iff] at hz
    rw [int_102.Sub.mem_matrix_preimage_iff, matrix_mul_action_eq_comp_apply, indexed_kernel_sum_expansion, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [binary_monomial_at_infinity lie_103, coefficient_matrix_mul_vec_zero _ he0 lie_103]
      refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨(lift_polynomial_2 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, binary_monomial_at_infinity he0]
      funext u
      simp
    · have hy := step_mem_previous_subspace E hW n p ((weighted_atlas_transform.mem_coordinate_product_iff _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((indexed_sum_kernel s e (rational_coordinate_pair E) p).coeff 0) (int_102.Sub.le_iff_pointwise.1 (filtration_le_map_binary_monomial_row E h₀ hW n he) hy)
      rw [binary_monomial_at_infinity lie_103]
      convert hm using 1
      funext u
      simp [polynomial_vector_tuple]
  · rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.mem_matrix_preimage_iff]
    have h1 := hx
    rw [← lift_matrix_tuple_subspace E s n e] at h1
    refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨((lift_polynomial_2 E s).coeff 0)⁻¹ • arithmeticAction_1 A.M.W (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (int_102.Sub.mem_matrix_preimage_iff.1 h1), ?_⟩
    rw [map_smul, binary_monomial_at_infinity lie_103, binary_monomial_at_infinity he0, coefficient_matrix_mul_vec_zero _ he0 lie_103]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end com_125
