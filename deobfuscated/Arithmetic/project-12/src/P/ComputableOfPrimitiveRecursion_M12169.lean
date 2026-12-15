import P.ComputabilityCondition_M41728
import P.DedekindExtensionCondition_M60708
import P.ConstantH_M44363

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith.translated_modular_norm

theorem computable_of_primitive_recursion (hP : primitive_recursion_condition_2) (hC : primitive_recursion_condition_1) (hK : effective_function_condition) (hA : computable_predicate_condition) : w_arith.E.fueter_polya_condition_3 := by
  intro blockSize_1 cF h_arg_10806 hcF hO hF h_loc_3500 hG h_arg_4990 h_loc_4318
  obtain ⟨s, matrix_coordinate_polynomial_of_nondegenerate, kf, hmf, hkf, hc⟩ := h_arg_4990
  obtain ⟨F, hFc, hF'⟩ := h_loc_4318
  have hk : Computable₂ fun d t => pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) :=
    hK hP hC s matrix_coordinate_polynomial_of_nondegenerate kf hmf hkf
  have hS : Computable₂ fun d t => blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))) :=
    h_arg_10806.comp₂ hk
  have blo_104 : Computable₂ fun d t => F (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ blo_104 (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)))) + 1) *
      blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF blo_104 hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact vanishing_of_opposite_linear_forms _ _
  obtain ⟨h1, h2, h3, h4⟩ := successors_le_common_bound s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) hd (two_le_height_degree_bound d t)
  obtain ⟨k, hk⟩ : ∃ k, k = pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  have h_loc_14243 := hF' (IntegralLieBracketBasis (height_degree_bound_3 d t) × Fin d) (Fin 7 × Fin d) Unit (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t) + 1) (d + 1) (blockSize_1 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_le_515) (h3.trans h_le_515)
  have h_mem_1318 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 h_loc_14243
  rw [hk] at h_mem_1318
  exact hG cF hF h_loc_3500 s (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) d t _ _ hd (hc _) h_mem_1318

theorem polynomial_estimate_of_arithmetic_bounds_1 (hP : primitive_recursion_condition_2) (hH : abc_height_div_eq_log_of_coprime) (hV : dedekind_extension_condition_39) (hI : rat_prime_abs_norm_injective) (hN : dedekind_extension_property_3) (hQ : dedekind_residue_condition_3) :
    w_arith.E.packing_polynomial_condition_1 := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end w_arith.E.MultiplicativeMajorantFamily
