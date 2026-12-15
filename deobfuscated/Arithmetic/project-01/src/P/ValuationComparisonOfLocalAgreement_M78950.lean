import P.ResidueMatrixCondition_M90018
import P.DifferentialHeightDataMono_M70020
import P.PolynomialSpecializationConditionHolds_M60207

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.MatrixSubmodules_2
open Matrix SiegelGeometry PolynomialMatrix_4
open Fintype (card)

theorem valuation_comparison_of_local_agreement {κ : Type} [Fintype κ] [DecidableEq κ] {V : Matrix κ κ ℝ} {N : ℝ} (n : 0 < N) (h : V * V = N • V) :
    V.trace ≤ N * card κ := by
  have hf : IsIdempotentElem (toLin' (N⁻¹ • V)) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, smul_mul_smul_comm, h, smul_smul,
      inv_mul_cancel_right₀ n.ne']
  rw [← inv_mul_le_iff₀ n, ← smul_eq_mul, ← trace_smul, ← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  exact_mod_cast (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)

theorem _root_.TorsionPoints_1.P.residue_matrix_condition_holds : modular_residue_matrix_condition := by
  intro ι _ _ R N c Q w U definable_vector_combination l hc hR hW adj ⟨is_compatible_lie_extension, pr⟩
  obtain ⟨c₂, blm_100, hc₂, h₁⟩ := matrix_finiteness_holds ι c hc R definable_vector_combination l hR
  have hc₃ : 0 < min c c₂ := lt_min hc hc₂
  have def_100 : (min c c₂ ^ 2)⁻¹ ≤ E 2 R := le_succ_iterate_of_abs_le (k := 1) definable_vector_combination
    (abs_le_iterate.abs_le_iterate_inv_pow (abs_le_iterate.is_term_eval_section (inv_min_le (le_iterated_bound 1 hR) blm_100) (by positivity)) Le.exists_exponential_counting_parameters)
  have sq := card_self_prod_le definable_vector_combination l
  obtain ⟨_, -, -, h₂⟩ := matrix_finiteness_holds (ι × ι) _ (by positivity) _ (definable_vector_combination.E 2) (up sq) def_100
  obtain ⟨C, auxiliary_height_bound, h₅⟩ := polynomial_specialization_condition_holds_6 (ι × ι) _ (by positivity) _ (definable_vector_combination.E 2) (up sq) def_100
  rw [exp_iterate_add] at auxiliary_height_bound
  obtain ⟨F, hF, polynomial_matrix_data_1⟩ : ∃ F : ℕ, C ≤ F ∧ (card (ι × ι) + 1) * (F * (card (ι × ι) + 1)) + 2 ≤ E 12 R :=
    ⟨_, auxiliary_height_bound, up (con_101 (k := 7) definable_vector_combination (Le.add (Le.mul (Le.add (Le.measure_singleton_eq_zero (up sq)) Le.exists_exponential_counting_parameters)
      (Le.mul (Le.measure_singleton_eq_zero le_rfl) (Le.add (Le.measure_singleton_eq_zero (up sq)) Le.exists_exponential_counting_parameters))) Le.exists_exponential_counting_parameters))⟩
  obtain ⟨pd, hW'⟩ := h₁ _ _ hW
  have hK := ((type_a_root_relations_1 ι ι _ Q _ hc₃ ((type_a_root_relations_1 ι ι c Q _ hc hW).1 _ hc₃ (min_le_left _ _))).2 Q⁻¹ _
    ((type_a_root_relations_1 ι ι c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _))).1
  have hKu := (h₂ _ _ hK).1.det_pos.ne'.isUnit
  have n : (0 : ℝ) < N := Nat.cast_pos.2 is_compatible_lie_extension
  choose y hy tr using fun p : ι × ι => pr (single p.1 p.2 1)
  obtain ⟨v, wed_100⟩ : ∃ v : Matrix (ι × ι) (ι × ι) ℤ, ∀ q p, v q p = y p q.1 q.2 := ⟨of fun q p => _, fun _ _ => rfl⟩
  have key : ∀ a ∈ U, (fun q : ι × ι => (a q.1 q.2 : ℝ)) ᵥ* (kroneckerMap (· * ·) Q Q⁻¹ * real_matrix_of_int v) =
      (N : ℝ) • (fun q : ι × ι => (a q.1 q.2 : ℝ)) ᵥ* kroneckerMap (· * ·) Q Q⁻¹ := fun a m => by
    obtain ⟨k, b, com_109, combine_algebra_blocks, e⟩ := adj a m
    have e' : local_parameter ℝ b = k • (Q⁻¹ * ((local_parameter ℝ a)ᵀ * Q)) := by
      rw [← Matrix.mul_smul, ← e, nonsing_inv_mul_cancel_left _ _ pd.det_pos.ne'.isUnit]
    have f : ∀ q, k * ((fun q : ι × ι => (a q.1 q.2 : ℝ)) ᵥ* kroneckerMap (· * ·) Q Q⁻¹) q = b q.2 q.1 := fun q => by
      refine Eq.trans ?_ (congrFun (congrFun e' q.2) q.1).symm
      simp only [vecMul, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type_right, Matrix.smul_apply, nsmul_eq_mul,
        Matrix.mul_apply, transpose_apply, map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hW'.1.apply q.2 j]; ring
    rw [← vecMul_vecMul]
    generalize _ ᵥ* kroneckerMap (· * ·) Q Q⁻¹ = x at f
    ext p
    have := tr p b combine_algebra_blocks
    rw [sub_mul, trace_sub, sub_eq_zero, Matrix.smul_mul, trace_smul, trace_single_mul, one_smul, nsmul_eq_mul] at this
    refine mul_left_cancel₀ (Nat.cast_pos.2 com_109).ne' ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, f, ← Int.cast_natCast N, ← Int.cast_mul, this]
    simp only [vecMul, dotProduct, Finset.mul_sum, ← mul_assoc, f, real_matrix_of_int, map_apply, wed_100, trace, diag, Matrix.mul_apply,
      Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul]
    simp only [mul_comm]
  have parity_subring := hK.1.eq
  generalize kroneckerMap (· * ·) Q Q⁻¹ = K at key hK hKu parity_subring
  have e₁ : (real_matrix_of_int v)ᵀ * (K * real_matrix_of_int v) = (N : ℝ) • ((real_matrix_of_int v)ᵀ * K) := by
    ext p q
    have := congrFun (key _ (hy p)) q
    simp only [← wed_100] at this
    exact this
  have e₂ : K * real_matrix_of_int v = (real_matrix_of_int v)ᵀ * K := smul_right_injective _ n.ne' (by
    have := congrArg transpose e₁
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, parity_subring, Matrix.mul_assoc, e₁] at this
    exact this.symm)
  have e₃ : K⁻¹ * (real_matrix_of_int v)ᵀ * K = real_matrix_of_int v := by rw [Matrix.mul_assoc, ← e₂, nonsing_inv_mul_cancel_left _ _ hKu]
  have e₄ : real_matrix_of_int v * real_matrix_of_int v = (N : ℝ) • real_matrix_of_int v := by
    conv_lhs => rw [← e₃, Matrix.mul_assoc, Matrix.mul_assoc, e₃, e₁, Matrix.mul_smul, ← Matrix.mul_assoc, e₃]
  have norm_sq_mul_pow_le_sum_of_squares := h₅ K _ ((card (ι × ι) + 1) * N ^ 2) {v} hK (by positivity) (by
    rintro _ rfl
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₃, e₄, trace_smul, smul_eq_mul]
    nlinarith [valuation_comparison_of_local_agreement n e₄]) v rfl (by rw [e₃]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  obtain ⟨Y, hY, prime_exponent⟩ : ∃ Y : ℕ, (∀ p i j, |y p i j| ≤ Y) ∧ (card (ι × ι) + 1) * Y ≤ exists_uniform_valuation_bound_of_is_algebraic 12 R N := by
    refine ⟨F * (card (ι × ι) + 1) * N ^ 2, fun p i j => ?_, le_trans ?_ (Nat.pow_le_pow_right (by omega) polynomial_matrix_data_1)⟩
    · have := (norm_sq_mul_pow_le_sum_of_squares (i, j) p).trans (mul_le_mul_of_nonneg_right hF (by positivity))
      rw [wed_100, ← mul_assoc] at this
      exact_mod_cast this
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) 2)
  replace prime_exponent : (card (ι × ι) + 1) * (Y : ℤ) ≤ exists_uniform_valuation_bound_of_is_algebraic 12 R N := by exact_mod_cast prime_exponent
  have pol_105 : 0 ≤ card (ι × ι) * (Y : ℤ) := by positivity
  intro a m
  have s : ∀ i j, N * a i j = ∑ p : ι × ι, a p.1 p.2 * y p i j := fun i j => by
    have := congrArg (· ᵥ* K⁻¹) (key a m)
    simp only [e₂, smul_vecMul, vecMul_vecMul, mul_nonsing_inv_cancel_right _ _ hKu, mul_nonsing_inv _ hKu, vecMul_one] at this
    have := congrFun this (i, j)
    simp only [vecMul, dotProduct, transpose_apply, real_matrix_of_int, map_apply, wed_100, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast this.symm
  have N' : (0 : ℤ) < N := Nat.cast_pos.2 is_compatible_lie_extension
  rw [← sub_add_cancel a (∑ p : ι × ι, (a p.1 p.2 / N) • y p)]
  refine add_mem (AddSubgroup.subset_closure ⟨sub_mem m (sum_mem fun p _ => zsmul_mem (hy p) _), fun i j => ?_⟩)
    (sum_mem fun p _ => zsmul_mem (AddSubgroup.subset_closure
      (by exact ⟨hy p, fun i j => (hY p i j).trans (by linarith)⟩)) _)
  refine le_trans (le_of_mul_le_mul_left ?_ N') (show card (ι × ι) * (Y : ℤ) ≤ _ by linarith)
  rw [← abs_of_pos N', ← abs_mul, abs_of_pos N', Matrix.sub_apply, mul_sub, s, Matrix.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, mul_left_comm, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← sub_mul, ← Int.emod_def, abs_mul,
    abs_of_nonneg (Int.emod_nonneg _ N'.ne')]
  exact mul_le_mul (Int.emod_lt_of_pos _ N').le (hY p i j) (abs_nonneg _) N'.le

end TorsionPoints_1.P.MatrixSubmodules_2
