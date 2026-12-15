import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
variable {D : IsHypersurfacePresentation}

theorem re_half_imaginary_mul_sub (a b : ℝ) : ((2 : ℂ)⁻¹ * (I * a - b)).re = -b / 2 := by
  have : (I * a - b : ℂ).re = -b := by simp
  rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp, re_ofReal_mul, this]
  ring
theorem exists_frame_representative {R : Type} [Ring R] {g g' A : R} (e : g * g' = 1) (h : A ^ 3 = 0) : (g' * A * g) ^ 3 = 0 :=
  calc _ = g' * A * (g * g') * A * (g * g') * A * g := by simp only [pow_three, mul_assoc]
    _ = g' * A ^ 3 * g := by rw [e]; simp only [pow_three, mul_assoc, one_mul, mul_one]
    _ = 0 := by rw [h, mul_zero, zero_mul]
theorem norm_le_projection_of_ad_cube_zero : ∃ C : ℝ, 0 < C ∧ ∀ x : complex_coordinate_condition D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ C * ‖D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x‖ := by
  obtain ⟨s, s0, hs⟩ := holds_after_finite_extension.AnalyticMap_3.involution_compression D.mem.2
  obtain ⟨C, C0, hC⟩ := holds_after_finite_extension.AnalyticMap_3.smooth_bilinear_compact_bound (toBilin' (scaled_mul_mem_filtration D.L ℝ))
  refine ⟨4 * C / s, by positivity, fun x h => ?_⟩
  have com_109 : x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 := by
    rw [dot_killing_mul_vec_eq_trace_2]
    exact (isNilpotent_trace_of_isNilpotent ⟨2, by rw [← sq, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h, zero_mul]⟩).eq_zero
  have shifted_commutator_sandwich_eq_zero := hs x
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq (ad D.L ℝ D.y₀), ← mulVec_mulVec, mulVec_add, mulVec_smul,
    dotProduct_neg, dotProduct_add, dotProduct_smul, com_109, smul_eq_mul] at shifted_commutator_sandwich_eq_zero
  have mul_106 : ‖ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x‖ ≤ 2 * ‖D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have e : ((D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x) i).re = -(ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x) i / 2 := by
      rw [holds_after_finite_extension.NaturalScalarFamilyCondition.pm_mul_vec_apply, complex_structure_intertwines_adjoint, complex_structure_intertwines_adjoint]; exact re_half_imaginary_mul_sub _ _
    have := (abs_re_le_norm ((D.pm D.y₀ *ᵥ block_mem_lie_algebra_iff x) i)).trans (norm_le_pi_norm _ i)
    rw [e, abs_div, abs_neg, abs_two] at this
    rw [Real.norm_eq_abs]
    linarith
  have b := hC x (ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x)
  rw [toBilin'_apply', Real.norm_eq_abs] at b
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ z
  linarith only [shifted_commutator_sandwich_eq_zero, b, neg_abs_le (x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ ad D.L ℝ D.y₀ *ᵥ ad D.L ℝ D.y₀ *ᵥ x),
    mul_le_mul_of_nonneg_left mul_106 (mul_pos C0 z).le]
theorem exists_coordinate_abs_ge_one (γ : matrix_transformation_group D.n) {v : complex_coordinate_condition D.n ℤ} (h : v ≠ 0) : ∃ i, 1 ≤ |(exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ fun i => (v i : ℝ)) i| := by
  have n : γ.1 *ᵥ v ≠ 0 := fun z => h (by
    have := congrArg (γ⁻¹.1 *ᵥ ·) z
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n
  refine ⟨i, le_of_le_of_eq ?_ (congrArg abs ((Int.castRingHom ℝ).map_mulVec γ.1 v i))⟩
  rw [eq_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi
theorem period_vector_norm_bound (a : D.CompactDomainData) : ∃ B : ℝ, 0 ≤ B ∧ ∀ K : ℝ, 1 ≤ K → ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ K) → ∀ x ∈ a.K, ∀ y,
    D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y → ‖y‖ ≤ B * K := by
  obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
  refine ⟨|B| + ∑ j, ‖fun i => (a.N j i : ℝ)‖, by positivity, fun K K1 t ht x hx y h => ?_⟩
  have e := norm_sub_le (y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) (∑ j, (t j / 2) • fun i => (a.N j i : ℝ))
  rw [add_sub_cancel_right] at e
  rw [add_mul, Finset.sum_mul]
  refine e.trans (add_le_add ((hB t (fun j => (ht j).1) x hx y h).trans ((le_abs_self B).trans
    (le_mul_of_one_le_right (abs_nonneg B) K1))) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [norm_smul, Real.norm_of_nonneg (by linarith [(ht j).1]), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [(ht j).1, (ht j).2]) (norm_nonneg _)

end finite_scale_index.Z.PolynomialDifferentials_2
