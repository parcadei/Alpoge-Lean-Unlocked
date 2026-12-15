import P.PlaneCurveParametrizationData_M88167
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
import P.TracePreservingMatrixBound_M55556
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.int_102
open Matrix Finset NormedSpace Filter Topology
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 WronskianValuationBounds bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData paired_transform_approximation)
open polynomial_differentiation_condition_1.A
variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A B : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {g h : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ}
open polynomial_differentiation_condition_1 (adjoint_differential_measure_condition wronskian_bounded_approximation measure_family_condition differential_independence_1)
open is_adjoint_weight_basis.Int_101
variable {X : ℕ} {q : ℚ}
theorem weighted_irreducibility_family (block_diag_mem_symplectic_lie : measure_family_condition) (analytic_condition_of_finset : differential_independence_1) (n m : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 33) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (D : IsHypersurfacePresentation) ρ ψ a z y t e X q, D.n ≤ n → LieRepresentationData (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x = Pᵀ * P ∧ (∀ b ∈ PlaneCurveParametrizationData ρ a d, b ∈ graph_coordinates.range) ∧ BoundedLatticePairs (N := N) {b | Commute b (bifiltration_and_deriv_compatibility_of_over a)}
      (Submodule.span ℤ (PlaneCurveParametrizationData ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := And.intro (analytic_condition_of_finset n) (And.intro (block_diag_mem_symplectic_lie n) (trace_preserving_matrix_bound m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * curve_point_vanishing_of_fiber_hypotheses, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, zero_free_polydisc_iff_ring_bifiltration⟩ := R.pair
  have o : D.OrderedFamilyIso D 1 := (p.inv 0).2.1 ▸ ordered_family_iso_mul_1 (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, exists_rational_intertwiner_of_weight_vanishing, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (exists_integral_matrix_scaling.2 ⟨1, one_pos, le_rfl, 1, by simp [rational_transform_eq]⟩)
    ⟨R.cut.2.1, by simp [rational_transform_eq]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨P, P', i, complex_auxiliary_function_1⟩ := exists_invertible_gram_factor_1 (show (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x).PosDef from algebraic_coordinates_of_mem p R.cut.2.1 zero_free_polydisc_iff_ring_bifiltration hx)
  have i' := mul_eq_one_comm.1 i
  choose k com_109 shifted_commutator_sandwich_eq_zero mul_106 using fun j => exists_integral_matrix_scaling.1 (R.den.1 j)
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • bifiltration_and_deriv_compatibility_of_over (ρ j) ∈ graph_coordinates.range := ⟨∏ j, k j, prod_pos fun j _ => com_109 j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (shifted_commutator_sandwich_eq_zero j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (mul_106 j) _⟩
  have int : ∀ b ∈ PlaneCurveParametrizationData ρ a d, b ∈ graph_coordinates.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := exists_integral_matrix_scaling.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [optional_sum_weight, smul_sum, smul_comm d, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, bifiltration_and_deriv_compatibility_of_over a} ∪ Set.range fun j => d • optional_sum_weight ρ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (U.1ᵀ j)))
  have s1 : s ⊆ PlaneCurveParametrizationData ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (bifiltration_and_deriv_compatibility_of_over a)ᵀ * (Pᵀ * P) = Pᵀ * P * -bifiltration_and_deriv_compatibility_of_over a := by
    rw [← complex_auxiliary_function_1, ← mul_assoc, transpose_mul_eq_neg_mul p, neg_mul, mul_neg, mul_assoc, mul_assoc, (commute_coordinate_exponent p (.refl _) (commute_of_representation p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (transform_compatible m ℝ)) = {b | Commute b (bifiltration_and_deriv_compatibility_of_over a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (commute_of_representation p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← rational_transform_eq, ← weighted_sum_single, ← one_mulVec (Pi.single j 1), ← map_one graph_coordinates, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, coordinate_map_eq_sum, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (real_linear_combination ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • optional_sum_weight ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (mem_adjoin_of_commute p zero_free_polydisc_iff_ring_bifiltration R.congruent_up_to_unit_transfer u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (exists_alg_equiv_of_fixed_values i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (log_product_ratio_le_matrix_bound.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine normalized_inverse_of_trace_bound i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [bifiltration_and_deriv_compatibility_of_over, trace, mul_apply] using this) two_pos.le
      refine normalized_inverse_of_trace_bound (y := -(d • optional_sum_weight ρ (L.affine_map_intertwines D.L x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (U.1ᵀ j))))) i (by
        simp only [← complex_auxiliary_function_1, transpose_smul, smul_mul_assoc, ← mul_assoc, weight_intertwine_neg p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, weighted_action_identity p hx, mul_assoc]) (by positivity) ?_
      have evr_100 := (trace_ratio_eq R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (quadratic_form_nonneg_of_mem hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left evr_100 d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact pow_le_restrict_scalars log_product_ratio_le_matrix_bound (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans log_product_ratio_le_matrix_bound)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans log_product_ratio_le_matrix_bound)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (bifiltration_and_deriv_compatibility_of_over a)ᵀ * bᵀ = bᵀ * (bifiltration_and_deriv_compatibility_of_over a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have h_le_5781 : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (ranked_height_criterion i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * y from h_le_5781.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * bifiltration_and_deriv_compatibility_of_over a - aQ * y - (bifiltration_and_deriv_compatibility_of_over a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, complex_auxiliary_function_1, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩
end finite_scale_index.is_adjoint_weight_basis.int_102
