import P.ValuationAevalEqOneMap_M30243
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_action_eq (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (γ : GermExpressionBound g) (v : invariant_forms_submodule g) (wed_100 : v ∈ weight_submonoid g) : sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (deriv_eq_sub_base_value g).2.2.2 γ v wed_100
  rw [← Matrix.fromBlocks_toBlocks (integral_matrix_over_ring ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : arithmeticAction_1 γ.1 (sym v) = ((integral_matrix_over_ring ℂ γ).toBlocks₁₁ * sym v + (integral_matrix_over_ring ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem exists_normalized_inverse (A : upper_half_plane_relation g ℝ) : ∃ B, has_normalized_inverse_data B A :=
  ⟨∑ p : power_series_order_ideal g × power_series_order_ideal g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : power_series_order_ideal g × power_series_order_ideal g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem norm_kernel_nonneg (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℝ) : 0 ≤ norm_kernel_descent τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, period_quadratic_form_decomposition τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem one_add_pow_of_sq_zero {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem constant_prod_pow_pred_eq_one : paired_representation_derivative_condition := by
  intro deriv_eq_sub_base_value tensor_valuation_bound valuation_aeval_eq_one_map analytic_germ_condition_holds exists_universal_support_polynomial eve_101 g m β T han hm hm0 hT hper
  obtain ⟨C, integral_finset, hC⟩ := valuation_aeval_eq_one_map g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ matrix_point_compatibility := fun y hy => by simpa [matrix_point_compatibility] using hy
  have log_height_add_le_of_finrank_le : ∀ u ∈ matrix_point_compatibility, ∀ n : ℕ, u + n * m ∈ matrix_point_compatibility := fun u hu n => by simpa [matrix_point_compatibility] using hu
  have iter : ∀ u ∈ matrix_point_compatibility, ∀ n : ℕ, β (u + n * m) = act_on_analytic_coordinates (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (deriv_eq_sub_base_value g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((deriv_eq_sub_base_value g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (log_height_add_le_of_finrank_le u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (act_on_analytic_coordinates (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := analytic_germ_condition_holds g β han hm _ (hyI y hy) _ (log_height_add_le_of_finrank_le _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have scaled_span_pow_mul_mem : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      norm_kernel_descent (sym (β (y * I))) (integral_matrix_over_ring ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * norm_kernel_descent (sym (β (y * I))) x := by
    intro y hy n x
    rw [← kernel_norm_invariant_under_transform tensor_valuation_bound (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ exi_130 g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := exists_normalized_inverse (complex_of_rooted_direction_system (sym (β ((1 : ℝ) * I))))
    refine exists_universal_support_polynomial _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (integral_matrix_over_ring ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (scaled_span_pow_mul_mem 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have le_one_sub_inv_mul := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (norm_kernel_nonneg _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have bounded_field_representation_one : T = 1 → ∃ b, TwoPointTestFunction β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    eve_101 g m β han hm hm0 fun u hu => by rw [hper u hu, h, (deriv_eq_sub_base_value g).2.2.1 _ (hm hu)]
  have hrec : plane_map_condition β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have form_nonneg_of_mem : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have wed_100 := hm (hyI y hy0)
    have hv' : sym (act_on_analytic_coordinates γ (β (y * I))) ∈ exi_130 g := ((deriv_eq_sub_base_value g).2.2.2 γ _ wed_100).2.1
    have h_loc_13817 : (integral_matrix_over_ring ℝ T - 1) * (integral_matrix_over_ring ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : integral_matrix_over_ring ℝ (T ^ n) = 1 + n • (integral_matrix_over_ring ℝ T - 1) := by
      rw [← one_add_pow_of_sq_zero _ h_loc_13817, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, norm_kernel_descent (sym (β (y * I))) ((integral_matrix_over_ring ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * norm_kernel_descent (sym (β (y * I))) x := by
      intro x
      have a1 := scaled_span_pow_mul_mem y hy0 n x
      have a2 := norm_kernel_nonneg _ wed_100 x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have le_one_sub_inv_mul := norm_kernel_nonneg _ wed_100 ((2 : ℝ) • x + (n : ℝ) • ((integral_matrix_over_ring ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (integral_matrix_over_ring ℝ T - 1) *ᵥ x = z at a1 le_one_sub_inv_mul ⊢
      have iterate_two_pow_le_ack := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [norm_kernel_descent, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
      nlinarith
    have hi : integral_matrix_over_ring ℝ γ * integral_matrix_over_ring ℝ γ⁻¹ = 1 := by rw [← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one]
    have e : integral_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1 = integral_matrix_over_ring ℝ γ * ((integral_matrix_over_ring ℝ T - 1) * integral_matrix_over_ring ℝ γ⁻¹) := by
      rw [integral_matrix_mul_2, integral_matrix_mul_2, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (integral_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kernel_norm_invariant_under_transform tensor_valuation_bound γ _ wed_100]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← kernel_norm_invariant_under_transform tensor_valuation_bound γ _ wed_100, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one form_nonneg_of_mem]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (integral_matrix_over_ring ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : GermExpressionBound g).1) i j : ℤ) : ℝ) := by
        rw [← real_matrix_map_one, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (bounded_field_representation_one h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold PlaceSpecialization
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, sym_action_eq deriv_eq_sub_base_value _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := exists_normalized_inverse (lift_paired_indices b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖lift_paired_indices (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((tensor_valuation_bound g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := bounded_field_representation_one (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(deriv_eq_sub_base_value g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end SiegelGeometry.weighted_degree_sequence_condition
