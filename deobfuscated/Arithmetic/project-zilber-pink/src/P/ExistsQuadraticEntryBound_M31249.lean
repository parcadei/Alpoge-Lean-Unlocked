import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671
import P.ExistsFrameRepresentative_M69324
import P.ExistsIntegralAdjointSeparator_M62955

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation K K.P Filter Matrix

theorem exists_quadratic_entry_bound (D : IsHypersurfacePresentation) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : complex_coordinate_condition D.n ℝ, ∀ i j, |D.exists_exponential_summability y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := finite_scale_index.holds_after_finite_extension.AnalyticMap_3.exists_ad_norm_bound D.L
  set f := LinearMap.toContinuousLinearMap (scaled_mul_mem_filtration D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : complex_coordinate_condition D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have weighted_idempotent_presentation : D.exists_exponential_summability y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have witt_linear_map : ∀ v, f v = scaled_mul_mem_filtration D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [witt_linear_map, IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : complex_coordinate_condition D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.exists_exponential_summability y i j = (D.exists_exponential_summability y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.exists_exponential_summability y i j| = ‖(D.exists_exponential_summability y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.exists_exponential_summability y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [weighted_idempotent_presentation, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have bracket_quadratic_form_le : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have definable_formula_exists_arrays : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left definable_formula_exists_arrays (norm_nonneg f)).trans (le_of_eq (by ring))

theorem iterate_step {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem fraction_generators_iteration_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) : normal_level_definability_and_projection (mem_succ_of_bounded_iteration F) := by
  intro D R b h l
  have := automorphic_norm_condition.coordinate_row_pairing box_parametrization_principle.local_height_condition_holds_3 h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  have B : ContainsSpecialLinear_1 (A 200 R) := (coordinate_row_pairing h.1).definable_vector_combination 200
  have legendre_parameter : A 1 (A 200 R) ≤ b := (iterate_step 200).trans_le ((iterate_mono_3 g R (j := 201) (i := 0) (k := 99)).trans (iterate_le_of_le_ninety_nine g l))
  have d : PointedDifferentialAlgebra (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x)) ∧
      (∀ i j, |D.exists_exponential_summability y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.ProductFieldAutomorphism D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : complex_coordinate_condition D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x‖ := unary_relation_complexity_bound (coordinate_row_pairing h.1) 200
  obtain ⟨K1, -, h1⟩ := finite_scale_index.lie_matrix_subgroup.Int_100.low D
  obtain ⟨K2, -, h2⟩ := exists_quadratic_entry_bound D
  obtain ⟨prime_level_subgroup_1, -, h3⟩ := finite_scale_index.lie_matrix_subgroup.Int_100.exists_uniform_residue_bound D
  obtain ⟨EffectiveFiberHypotheses, -, h5⟩ := finite_scale_index.Z.PolynomialDifferentials_2.norm_le_projection_of_ad_cube_zero (D := D)
  refine prime_of_automorphism_compatibility B d ?_ legendre_parameter
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop prime_level_subgroup_1, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop EffectiveFiberHypotheses] with u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 h_loc_20248
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (finite_scale_index.lie_matrix_subgroup.Int_100.dot_mul_vec_nonneg_of_mem hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right triple_sub_one_mul_eq_zero (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right h_loc_20248 (norm_nonneg _))

end PolynomialMethods.multivariate_polynomial_condition_29
