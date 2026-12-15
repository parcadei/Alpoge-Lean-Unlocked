import P.UniformBoundSelfAdjointIntegralMatrix_M10432
import P.TrdegOfIndependentCoordinatePolynomial_M99357
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.R
open Matrix finite_scale_index.L
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open scoped Kronecker
variable {n : ℕ} {L : IntegralLieBracket n} {y z : complex_coordinate_condition n ℝ}

theorem height_bound_of_arithmetic_bound (det_102 : SiegelGeometry.obs_100) : unlikely_intersection_height_bound := fun D P c hc => by
  obtain ⟨C, H⟩ := uniform_bound_self_adjoint_integral_matrix det_102 (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b evr_100 blm_100 using fun i => d.2 (Pi.single i 1)
  let v : transform_compatible D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) = ∑ i, (a i : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i) := fun a => by ext; simp [v, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : complex_coordinate_condition D.n ℤ, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = ∑ i, (a i : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) := fun a => by ext; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]
  have r1 : ∀ x, real_matrix_of_int v *ᵥ x ∈ derivation_residue_set U := fun x => by
    rw [show real_matrix_of_int v *ᵥ x = ∑ i, x i • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i)) by ext; simp [v, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, real_matrix_of_int, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (local_approximation_bound.mem_real_span_of_rational_duals (evr_100 i))
  have r2 : ∀ x ∈ derivation_residue_set U, (((N : ℝ) • 1 - real_matrix_of_int v)ᵀ * scaled_mul_mem_filtration D.L ℝ) *ᵥ x = 0 := fun x hx =>
    local_approximation_bound.map_mem_of_generators_mem (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := local_approximation_bound.real_cast_bilinear_form ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i)) a
      rw [blm_100 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, real_matrix_of_int, h]) hx
  have add_le_mul_add_div : ((N : ℝ) • 1 - real_matrix_of_int v)ᵀ * D.exists_exponential_summability y * real_matrix_of_int v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (local_approximation_bound.mul_vec_mem_residue_set o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (scaled_mul_mem_filtration D.L ℝ)] at this
    rw [zero_mulVec, show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have is_compatible_lie_extension : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have auxiliary_polynomial_substitution_1 : (D.exists_exponential_summability y)ᵀ = D.exists_exponential_summability y := (local_approximation_bound.matrix_pos_def_of_mem hy).1
  have u := (local_approximation_bound.matrix_pos_def_of_mem hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at add_le_mul_add_div
  have s : (real_matrix_of_int v)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * real_matrix_of_int v := smul_right_injective _ is_compatible_lie_extension.ne' (by
    have := congrArg transpose add_le_mul_add_div
    simp only [transpose_smul, transpose_mul, auxiliary_polynomial_substitution_1, transpose_transpose, ← mul_assoc] at this
    exact this.trans add_le_mul_add_div.symm)
  have q : real_matrix_of_int v * real_matrix_of_int v = (N : ℝ) • real_matrix_of_int v := by
    rw [← nonsing_inv_mul_cancel_left _ (real_matrix_of_int v * real_matrix_of_int v) u.isUnit, ← mul_assoc (D.exists_exponential_summability y), ← s, ← add_le_mul_add_div, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_nat_trace_of_idempotent (e := (N : ℝ)⁻¹ • real_matrix_of_int v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ is_compatible_lie_extension.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ is_compatible_lie_extension.ne'] at mul_106
    have : (k : ℝ) ≤ D.n := by exact_mod_cast shifted_commutator_sandwich_eq_zero.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, mul_106, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos is_compatible_lie_extension is_compatible_lie_extension])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (evr_100 i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, blm_100 i x hx, smul_zero]

end finite_scale_index.R
