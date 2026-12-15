module

public import P.MemStepOfMemPrevious_M73819

@[expose] public section

noncomputable section
namespace com_125
namespace PolynomialLinearAlgebra
open Ari_102 Polynomial

section Values
variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}

theorem mem_tuple_subspace_iff {n : ℤ} {e : ℕ} {x : Fin e → A.M.W} :
    x ∈ (unimodular_tuple_subspace E s n e).1 ↔ ∀ v, x ∈ (unimodular_coordinate_submodule E v (n * s v) e).1 := by
  rw [unimodular_tuple_subspace, ← Finset.inf_univ_eq_iInf, int_102.Sub.finset_inf_val, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem weighted_derivative_subspace (h₀ : E.uniform_polynomial_criterion (0, 1)) (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (block_index_matrix E s e) (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n e)
      (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v) := by
  have hle := tuple_step_sum_formula E hW n he
  have exists_det_difference_representation : ∀ S : A.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ (block_index_matrix E s e)) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (int_102.Sub.le_iff_pointwise.2 fun x hx => ?_)
    have h2 : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_index_matrix E s e)) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [int_102.Sub.mem_matrix_preimage_iff] at this
      simpa using this
    rw [eq_zero_of_block_matrix_action_zero E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : Fin_101.eta_100 (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) ≤ Fin_101.eta_100 (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix (block_index_matrix E s e)
      (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n e)
        (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (tuple_subspace_ratio_bound E s n e).trans (le_of_eq ?_)
    have is_unit_of_matrix_base_change := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (block_index_matrix E s e)) (DenseRationalPlaceSystem.is_big_o_finset_sum (unimodular_tuple_subspace E s n e)
      (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [exists_det_difference_representation, Fin_101.bottom_weight_eq_zero, add_zero] at is_unit_of_matrix_base_change
    rw [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, ← is_unit_of_matrix_base_change, DenseRationalPlaceSystem.is_big_o_finset_sum, Fin_101.measure_sum_index_submodule, weighted_atlas_transform.rank_direct_sum_eq_sum, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (Fin_101.subspace_measure_strict_mono hlt) (not_lt.2 hlg)

theorem binary_monomial_at_infinity {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    arithmeticAction_1 A.M.W (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨0, he⟩]
  · simp [weighted_atlas_transform.binary_monomial_row]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [weighted_atlas_transform.binary_monomial_row, zero_pow this]
  · simp

theorem coefficient_matrix_mul_vec_zero (Q : ℚ[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → A.M.W) :
    arithmeticAction_1 A.M.W (weighted_atlas_transform.rectangular_polynomial_matrix Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single ⟨0, he⟩]
  · simp [weighted_atlas_transform.rectangular_polynomial_matrix]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [weighted_atlas_transform.rectangular_polynomial_matrix, hj0]
  · simp

theorem lift_polynomial_coeff_zero_ne_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) : (lift_polynomial_2 E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, lift_polynomial_2, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using coordinate_at_infinity_ne_zero E h₀ v)

theorem lift_square_mem_tuple_subspace (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : polynomial_vector_tuple e (lift_polynomial_2 E s ^ 2) y ∈ (unimodular_tuple_subspace E s n e).1 := by
  rw [mem_tuple_subspace_iff]
  intro w
  have exists_normalized_moment_derivative : (1 : ℚ[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := unit_tuple_mem_coordinate_submodule E w (mem_step_of_mem_previous E hW n w hy)
  have h1 := tuple_mul_prod_pair_pow E w exists_normalized_moment_derivative h0 (Finset.univ.erase w) (fun u => rational_coordinate_pair E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, polynomial_of_pair (rational_coordinate_pair E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (nat_degree_prod_linear_pow_le _ _ _).trans_lt (by omega)
  have h2 := pair_pow_mul_mem_coordinate_submodule E w hdP h1 (s w * 2)
  have hlo_173 : (polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := nat_degree_linear_pow_le (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := linear_pow_mul_tuple_mem E w hlo_173 h2 ((0 : ℚ), (1 : ℚ)) (e - 1 - 2 * ∑ v, s v)
  have hQ : polynomial_of_pair ((0 : ℚ), (1 : ℚ)) ^ (e - 1 - 2 * ∑ v, s v) * (polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      lift_polynomial_2 E s ^ 2 := by
    have e1 : polynomial_of_pair ((0 : ℚ), (1 : ℚ)) = 1 := by simp [polynomial_of_pair]
    rw [e1, one_pow, one_mul, hP, mul_one, lift_polynomial_eq_prod,
      ← Finset.mul_prod_erase Finset.univ (fun u => polynomial_of_pair (rational_coordinate_pair E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (polynomial_tuple_mem_congr E w (by omega)).1 h3

theorem filtration_le_map_binary_monomial_row (h₀ : E.uniform_polynomial_criterion (0, 1)) (hW : WeightedLatticeFiltration E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) e) (unimodular_tuple_subspace E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (lift_polynomial_2 E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (lift_polynomial_coeff_zero_ne_zero E h₀) (lift_polynomial_coeff_zero_ne_zero E h₀)
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨((lift_polynomial_2 E s ^ 2).coeff 0)⁻¹ • polynomial_vector_tuple e (lift_polynomial_2 E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (lift_square_mem_tuple_subspace E hW n he hy'), ?_⟩
  rw [map_smul, binary_monomial_at_infinity he0]
  funext u
  simp [polynomial_vector_tuple, smul_smul, inv_mul_cancel₀ hc]

end Values

end PolynomialLinearAlgebra

end com_125
