import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem PolynomialExpressionBound.mono {v : invariant_forms_submodule g} (wed_100 : v ∈ weight_submonoid g) {X X' : ℝ} (h : PolynomialExpressionBound v X) (hX : X ≤ X') : PolynomialExpressionBound v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using wed_100.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def invariant_function_algebra (g : ℕ) : Subalgebra ℂ (invariant_forms_submodule g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ weight_submonoid g, ∀ X : ℝ, 1 ≤ X → PolynomialExpressionBound v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v wed_100 X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v wed_100 X hX hs) (h' v wed_100 X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v wed_100 X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v wed_100 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v wed_100 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem analytic_form_condition_1.invariant_function_algebra {F : invariant_forms_submodule g → ℂ} (h : analytic_form_condition_1 F) : F ∈ invariant_function_algebra g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v wed_100 X hX hs =>
    (h v wed_100 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem denominator_det_norm_mem_function_space (γ : GermExpressionBound g) : (fun v : invariant_forms_submodule g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ invariant_function_algebra g := by
  have hs : is_analytic_matrix (invariant_function_algebra g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [sym_apply_2] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := is_analytic_matrix.det (𝓜 := invariant_function_algebra g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (invariant_function_algebra g).add_mem (((is_analytic_matrix.const _).mul hs) i j) (constant_mem_function_space _)
  exact ⟨C, n, hC, fun v wed_100 X hX hs => by simpa using h v wed_100 X hX hs⟩

theorem eventually_pow_mul_exp_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem reduced_period_matrix_monotone {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : WittCoordinateLift g} (h : Med_100 c τ) : Med_100 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem invariant_form_dependence_criterion (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (analytic_criterion : analytic_coordinate_action_laws) (analytic_independence_1 : action_and_reduced_period_expression_bounds) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : invariant_forms_submodule g → ℂ} (hF : analytic_form_condition_1 F)
    (γ : GermExpressionBound g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ weight_submonoid g, Med_100 c (sym (act_on_analytic_coordinates γ v)) →
      ‖exists_bounded_eliminant_of_invariant_family M T (sym v) * F v‖ ≤ C * ‖number_field_evaluation_estimate M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (analytic_independence_1 g).2 c hc
  obtain ⟨card_common_zeros_le_of_not_dvd, h2⟩ := (analytic_independence_1 g).1 γ⁻¹
  obtain ⟨vanishing_of_many_curve_points_2, n, matrix_geometry_identity, h3⟩ := (invariant_function_algebra g).mul_mem ((invariant_function_algebra g).pow_mem ((invariant_function_algebra g).add_mem (invariant_function_algebra g).one_mem (denominator_det_norm_mem_function_space γ)) k)
    hF.invariant_function_algebra
  obtain ⟨exists_small_kernel_vector_3, δ, hδ, h4⟩ := hB.decay
  obtain ⟨curve_point_bound_3, h5⟩ := eventually_pow_mul_exp_le (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|exists_small_kernel_vector_3| * (vanishing_of_many_curve_points_2 * ((|card_common_zeros_le_of_not_dvd| + 1) * (|C1| + 1) ^ 6) ^ n) * |curve_point_bound_3| / δ ^ (k + 4 ^ g), by positivity, fun v wed_100 hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (deriv_eq_sub_base_value g).2.2.2 γ v wed_100
  obtain ⟨s, hs1, det_eq_weight_two_minor⟩ := hs _ wed_100
  rw [← ((analytic_criterion g v).2 γ hd).2.1] at det_eq_weight_two_minor
  set t := witt_lift_scale (sym (act_on_analytic_coordinates γ v)) with ht
  have exc_101 : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have map_zeta_ratio_inv_action : PolynomialExpressionBound (act_on_analytic_coordinates γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [comparison_sym] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have determinant_product_equations_of_fintype := h2 _ hv' _ hX map_zeta_ratio_inv_action
  rw [← hact, inv_mul_cancel, (deriv_eq_sub_base_value g).2.2.1 v wed_100] at determinant_product_equations_of_fintype
  have unit_equation_ratio_height_le := h3 v wed_100 ((|card_common_zeros_le_of_not_dvd| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (determinant_product_equations_of_fintype.mono wed_100 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self card_common_zeros_le_of_not_dvd]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have h_le_7763 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have four_tuple_coordinates : ‖s‖ ^ k * ‖F v‖ ≤ vanishing_of_many_curve_points_2 * ((|card_common_zeros_le_of_not_dvd| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (unit_equation_ratio_height_le.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|card_common_zeros_le_of_not_dvd| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← h_le_7763, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have h_loc_6351 : δ ≤ ‖s‖ * ‖number_field_evaluation_estimate M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [det_eq_weight_two_minor, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have h_le_5733 : ‖s‖ ^ 4 ^ g * ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ ≤ |exists_small_kernel_vector_3| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, det_eq_weight_two_minor, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [exists_bounded_eliminant_of_invariant_family, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖number_field_evaluation_estimate M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖exists_bounded_eliminant_of_invariant_family M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖number_field_evaluation_estimate M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|exists_small_kernel_vector_3| * Real.exp (-(δ * t))) * (vanishing_of_many_curve_points_2 * ((|card_common_zeros_le_of_not_dvd| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖number_field_evaluation_estimate M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |exists_small_kernel_vector_3| * (vanishing_of_many_curve_points_2 * ((|card_common_zeros_le_of_not_dvd| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖number_field_evaluation_estimate M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t exc_101).trans (le_abs_self _)

theorem differential_matrix_independence : valued_extension_of_analytic_independence := by
  intro a2 deriv_eq_sub_base_value analytic_criterion analytic_independence_1 g M 𝒯 hL T hT k F hF h_loc_11455
  obtain ⟨hstab, -, hfin, eva_108, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, h_loc_10644, -, hB⟩ := hL
  have h_mem_2216 : ∀ τ ∈ exi_130 g, scalar_tower_polynomial_comparison τ ∈ weight_submonoid g := fun τ h => by
    show sym _ ∈ exi_130 g
    rwa [(deriv_eq_sub_base_value g).1 τ h]
  have hinv : ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, ∀ s : ℂ, number_field_evaluation_estimate M τ' = s • number_field_evaluation_estimate M τ →
      exists_bounded_eliminant_of_invariant_family M T τ' * F (scalar_tower_polynomial_comparison τ') = s ^ (k + 4 ^ g) * (exists_bounded_eliminant_of_invariant_family M T τ * F (scalar_tower_polynomial_comparison τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : exists_bounded_eliminant_of_invariant_family M T τ' = s ^ 4 ^ g * exists_bounded_eliminant_of_invariant_family M T τ := by
      simp only [exists_bounded_eliminant_of_invariant_family, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : exists_bounded_eliminant_of_invariant_family M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => eva_108 τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : act_on_analytic_coordinates γ (scalar_tower_polynomial_comparison τ) = scalar_tower_polynomial_comparison (arithmeticAction_1 γ.1 τ) := by rw [act_on_analytic_coordinates, (deriv_eq_sub_base_value g).1 τ hτ]
    have h3 := h_loc_11455 γ hγ _ (h_mem_2216 τ hτ) s (by rwa [h2, (deriv_eq_sub_base_value g).1 _ hτ', (deriv_eq_sub_base_value g).1 τ hτ]) (by rwa [(deriv_eq_sub_base_value g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have h_loc_15538 : ∀ T' : Finset (FiniteRelationWitnesses g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => exists_bounded_eliminant_of_invariant_family M T' (of τ))
      {τ | of τ ∈ exi_130 g} := fun T' => by
    classical
    unfold exists_bounded_eliminant_of_invariant_family
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.integral_of_derivation_valuation_bounds a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (h_loc_15538 T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => scalar_tower_polynomial_comparison (of τ)) τ
      (hF.1 _ (h_mem_2216 _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C analytic_geometry hC using invariant_form_dependence_criterion deriv_eq_sub_base_value analytic_criterion analytic_independence_1 hM hc' hB hT k hF
  have : Fintype (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) := Fintype.ofFinite _
  refine ⟨∑ q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_loc_10644 τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
  have wed_100 := h_mem_2216 τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (deriv_eq_sub_base_value g).2.2.2 h.1⁻¹ _ wed_100
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((analytic_criterion g _).2 γ ((deriv_eq_sub_base_value g).2.2.2 γ _ wed_100).1).2.1, (deriv_eq_sub_base_value g).1 τ hτ]
    exact reduced_period_matrix_monotone hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((trace_span_of_paired_scalars g M).inv_mem h.2) τ hτ
  have h2 : sym (act_on_analytic_coordinates h.1⁻¹ (scalar_tower_polynomial_comparison τ)) = arithmeticAction_1 (h.1⁻¹).1 τ := by rw [((analytic_criterion g _).2 _ hd).2.1, (deriv_eq_sub_base_value g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [comparison_sym] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => C q.out) (fun q _ => analytic_geometry _) (Finset.mem_univ _))
    (by positivity))

end SiegelGeometry.holds_for_admissible_forms
