import P.EvAlgebraMapMul_M96533
import P.ExistsEmbeddingTensorRetraction_M94276

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix MvPolynomial Metric
variable {D : IsHypersurfacePresentation}

theorem exists_indices_of_prime_presentation (transfer_invariant_valuation_predicate : scaled_integrality_and_embedding_bounds) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → GeometricallyPrimeLinearPresentation θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), RationalAutomorphismLevel D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → exists_positive_trace_ratio α *ᵥ y - y ∈ derivation_residue_set V →
        eval (θ (exists_positive_trace_ratio α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using bounded_differentiable_ball_estimate transfer_invariant_valuation_predicate
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := exists_pow_ge_polynomial (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y log_product_ratio_le_matrix_bound h_loc_3287 singleton_height_bound_iff h_arg_11824 ⟨m, I, Ψ, exi_136, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have eventually_eq_of_equal_invariants : (0 : ℝ) ≤ j := j.cast_nonneg
  have eval_int_mv_polynomial : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_loc_3287 : Y ≤ X + j := by linarith
  replace h_arg_11824 : W ≤ Real.exp (X + j) := h_arg_11824.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at eval_int_mv_polynomial h_loc_3287 h_arg_11824 hc z
  have ScaledDerivationConditions : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_arg_11824 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) eval_int_mv_polynomial _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le exi_136⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have exists_square_decomposition_of_quartic : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ singleton_height_bound_iff d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, s, -, eight_mul_sq_le_add_three_cube⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [eight_mul_sq_le_add_three_cube, ev_algebra_map_mul hΦ, z α N power_growth_estimate_of_le_pow (le_trans ?_ (Real.exp_le_exp.2 hc)) polynomial_bound_by_sixth_power, mul_zero]
  have exi_119 : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) exists_square_decomposition_of_quartic Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_loc_3287 (by positivity))))) h_arg_11824 (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) exi_119 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
