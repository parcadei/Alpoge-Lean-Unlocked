module

public import P.LiftPolynomialEqProd_M34514

@[expose] public section

noncomputable section
namespace com_125
namespace PolynomialLinearAlgebra
open Ari_102 Polynomial

section point_set_degree_condition
variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {s : Fin k → ℕ} {e : ℕ}

def polynomial_of_block_coefficients (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  lift_polynomial_2 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * indexed_sum_kernel s e (rational_coordinate_pair E) p

theorem block_matrix_mul_vec_eq_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (cast_int_matrix ℚ (block_index_matrix E s e)).mulVec c r = (polynomial_of_block_coefficients E c).coeff r := by
  have h1 : ∀ j : Fin e, lift_polynomial_2 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (lift_polynomial_2 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, lift_coefficient_matrix_entry, right_entry_eq_kernel_coeff, weighted_atlas_transform.rectangular_polynomial_matrix,
    polynomial_of_block_coefficients, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem nat_degree_block_polynomial_le (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (polynomial_of_block_coefficients E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold polynomial_of_block_coefficients
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := nat_degree_prod_linear_pow_le Finset.univ (fun v => rational_coordinate_pair E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [lift_polynomial_eq_prod]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (nat_degree_indexed_sum_kernel_le he _ p)

theorem reflect_finset_sum {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_block_polynomial (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    reflect (e + ∑ v, s v - 1) (polynomial_of_block_coefficients E c) =
      (∏ v, polynomial_of_pair ((rational_coordinate_pair E v 0).2, (rational_coordinate_pair E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * indexed_sum_kernel s e (fun v a => ((rational_coordinate_pair E v a).2, (rational_coordinate_pair E v a).1)) p := by
  unfold polynomial_of_block_coefficients
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, lift_polynomial_eq_prod,
      reflect_mul _ _ (nat_degree_prod_linear_pow_le _ _ _) h2, swap_prod_polynomial_of_pair]
  · rw [reflect_finset_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflect_indexed_sum_kernel he]

theorem coordinate_at_infinity_ne_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using this

theorem coefficients_zero_of_block_polynomial_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
    (hc : polynomial_of_block_coefficients E c = 0) : c = 0 := by
  have hrel := reflect_block_polynomial E he c
  rw [hc, reflect_zero] at hrel
  have hd := coprime_kernel_relation (fun v => ((rational_coordinate_pair E v 0).2, (rational_coordinate_pair E v 0).1))
    (fun v => ((rational_coordinate_pair E v 1).2, (rational_coordinate_pair E v 1).1)) s (coordinate_degree s e) (fun v => coordinate_at_infinity_ne_zero E h₀ v)
    (fun v => is_coprime_polynomial_of_pair_of_mul_ne_mul fun h => E.det v (by
      simp only [rational_coordinate_pair] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => is_coprime_polynomial_of_pair_of_mul_ne_mul fun h => E.exists_uniform_weight_relation hvu (by
      simp only [rational_coordinate_pair] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : lift_polynomial_2 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [polynomial_of_block_coefficients, hr] using hc
  have hπ : lift_polynomial_2 E s ≠ 0 := by
    rw [lift_polynomial_eq_prod]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => coordinate_at_infinity_ne_zero E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [polynomial_of_pair, rational_coordinate_pair] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem block_matrix_kernel_eq_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (cast_int_matrix ℚ (block_index_matrix E s e)).mulVec c = 0) : c = 0 := by
  apply coefficients_zero_of_block_polynomial_zero E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [block_matrix_mul_vec_eq_coeff] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := nat_degree_block_polynomial_le E he c; omega)

theorem block_index_matrix_mul_vec_injective (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (block_index_matrix E s e).mulVec := by
  intro a b hab
  have h : (cast_int_matrix ℚ (block_index_matrix E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (block_index_matrix E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : cast_int_matrix ℚ (block_index_matrix E s e) = (block_index_matrix E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := block_matrix_kernel_eq_zero E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem eq_zero_of_block_matrix_action_zero (h₀ : E.uniform_polynomial_criterion (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_index_matrix E s e)) x = 0) : x = 0 := by
  have exists_det_difference_representation : LinearMap.ker (Matrix.toLin' (cast_int_matrix ℚ (block_index_matrix E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => block_matrix_kernel_eq_zero E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (cast_int_matrix ℚ (block_index_matrix E s e))).exists_leftInverse_of_injective exists_det_difference_representation
  have hst : LinearMap.toMatrix' g * cast_int_matrix ℚ (block_index_matrix E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (cast_int_matrix ℚ (block_index_matrix E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = arithmeticAction_1 A.M.W (LinearMap.toMatrix' g * cast_int_matrix ℚ (block_index_matrix E s e)) x := by rw [hst]; simp
    _ = arithmeticAction_1 A.M.W (LinearMap.toMatrix' g) (arithmeticAction_1 A.M.W (cast_int_matrix ℚ (block_index_matrix E s e)) x) := matrix_mul_action_eq_comp_apply _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem block_index_matrix_height_bound (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    rational_matrix_height_bound (cast_int_matrix ℚ (block_index_matrix E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have h_loc_576 : ∀ v a b, |E.exists_factorial_unit_threshold_of_std v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.exists_factorial_unit_threshold_of_std v a b).natAbs ≤ valued_linear_size (E.exists_factorial_unit_threshold_of_std v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.exists_factorial_unit_threshold_of_std ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((h_loc_576 _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(integral_coordinate_pair E v a).1| ≤ E.H := fun v a => h_loc_576 v a 0
  have h2 : ∀ v a, |(integral_coordinate_pair E v a).2| ≤ E.H := fun v a => h_loc_576 v a 1
  have bounded_field_representation_one : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have h_loc_530 : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |block_index_matrix E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [block_index_matrix, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := abs_coeff_prod_linear_pow_le Finset.univ (fun v => integral_coordinate_pair E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) bounded_field_representation_one (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ h_loc_530 (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, polynomial_of_pair (integral_coordinate_pair E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using abs_coeff_prod_linear_pow_le (Finset.univ.erase p.1) (fun v => integral_coordinate_pair E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) bounded_field_representation_one m
      have hq := abs_coeff_pair_pow_mul_le (h1 p.1 1) (h2 p.1 1) hp (coordinate_degree s e p.1 - p.2)
      have hl := abs_coeff_pair_pow_mul_le (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [block_index_matrix, Sum.elim_inr, indexed_sum_kernel, mul_assoc]
      rw [← exponent_sum_erase he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [cast_int_matrix, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end point_set_degree_condition

end PolynomialLinearAlgebra

end com_125
