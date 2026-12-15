import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ComplexTransformIdentity_M63148
import P.SumSqNormInnerMatrixMulVecEq_M67266
import P.HeightBoundOfArithmeticBound_M92387

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open Matrix finite_scale_index finite_scale_index.L
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)

theorem compatible_metric_valuation_estimate {D : IsHypersurfacePresentation} {R : ℕ} (hR : ContainsSpecialLinear_1 R) (hn : D.n ≤ R) {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {N : ℕ} {v : transform_compatible D.n ℤ}
    {P : matrix_transformation_group D.n} (hP : Adj_101 R P) (hr : D.CompatibleValuationFamily P (1 / R) y) (o : D.lie_subspace_compatible U y) (d : D.HomogeneousMetricData U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → complex_coordinate_condition D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have evr_100 : ∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have blm_100 : ∀ i, ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b i)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : transform_compatible D.n ℤ := (of b)ᵀ with wed_100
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
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := finite_scale_index.R.exists_nat_trace_of_idempotent (e := (N : ℝ)⁻¹ • real_matrix_of_int v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ is_compatible_lie_extension.ne'])
  have B := complex_transform_identity (Fin D.n) R hR (by simpa using hn) (D.exists_exponential_summability y) (real_matrix_of_int v) (real_matrix_of_int P.1) (real_matrix_of_int P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← finite_scale_index.R.real_matrix_of_int_mul, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [finite_scale_index.R.real_matrix_of_int_mul]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ is_compatible_lie_extension.ne'] at mul_106
      have : (k : ℝ) ≤ D.n := by exact_mod_cast shifted_commutator_sandwich_eq_zero.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, mul_106, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos is_compatible_lie_extension is_compatible_lie_extension])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem quadratic_factor_le_successor_bound {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have integral_polynomial_hypothesis_of_aux_conditions : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (PolynomialMethods.N.exi_138 x)))

theorem coordinate_sublattice_of_graded_generators {G : ℕ → ℕ} (g : GradedFractionGenerators G) : coordinate_sublattice_1 G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := compatible_metric_valuation_estimate hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (quadratic_factor_le_successor_bound hs.2.1.1).trans ((K.generated_subring_le g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem coordinate_sublattice_of_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : coordinate_sublattice_1 (mem_succ_of_bounded_iteration F) := coordinate_sublattice_of_graded_generators (PolynomialMethods.N.graded_generators_iterate g)

end PolynomialMethods.multivariate_polynomial_condition_29
