import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ExistsMaximalIdealOfValuation_M05898

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.MatrixContinuity
open finite_scale_index Matrix Complex Filter K finite_scale_index.L finite_scale_index.Z.PolynomialDifferentials_2
open analytic_on_complex_ball (differential_height_family_condition)
variable {D : IsHypersurfacePresentation} {a : D.CompactDomainData} {R b : ℕ}

instance matrix_transform_complexity {s : Sc} {i j k l : ℕ} {α : Type} [WeightedAutomorphyFactor ℝ α] [ScaleDominates s a.m k] [ScaleDominates s D.n j] [∀ x y, ScaleDominates s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : MapComplexityBound ℝ s f i] : PadicComplexValuation ℝ s (fun p => a.complex_linear_combination_1 (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : ScaleDominates s (smooth_transition_chain_rule ℝ α) i := ⟨h.p.c⟩
  (inferInstance : PadicComplexValuation ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem nat_abs_le_level_bound (a : D.CompactDomainData) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem midpoint_distance_sq_le (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (h : HeightGrowthBounds D R) (l : A 300 R ≤ b) (c : multivariate_polynomial_condition_29.BoundedProjectionData R a) : PeriodGrowthBounds R b a := by
  have B := h.1
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing B
  have : DomainScaleBound (coordinate_row_pairing B) D 0 := ⟨h⟩
  have : ScaleDominates (coordinate_row_pairing B) a.m 0 := ⟨(nat_abs_le_level_bound a).trans h.2.1.1⟩
  have : ∀ x y, ScaleDominates (coordinate_row_pairing B) (a.N x y).natAbs 0 := fun x y => .valuation_lifting_of_independent_triple (c.N x y)
  obtain ⟨ρ, h_loc_7310, e⟩ := c.K
  have : ScaleDominates (coordinate_row_pairing B) ρ 0 := ⟨h_loc_7310⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := c.transfer_invariant_valuation_predicate
  have : ∀ i, K.BoundedProjectionData ℚ (coordinate_row_pairing B) (π i) 0 := fun i => .sq_le_sum_norm_pow_sq (p0 i)
  have maximal_valuation_difference : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (NumberFieldPolynomials_5.iterate_bound_add.trans_le (NumberFieldPolynomials_5.level_bound_mono (by omega))).trans l
  have sq : ∀ {α : transform_compatible D.n ℚ}, dependent_automorphy_entries ℚ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 20) α → IteratedIdealBounds b α := fun q => sq_le_sq_add_error (fun i j => q (i, j, ())) ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans l)
  have iso := transpose_mul_form_eq_form_mul R (Nat.cast_pos.2 maximal_valuation_difference)
  have shifted_commutator_sandwich_eq_zero := top a p1 projection_eq_of_bracket_eq_zero R
  have sα : K.BoundedProjectionData ℚ (coordinate_row_pairing B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 maximal_valuation_difference).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact exists_uniform_bound_of_small_sq_integral _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso shifted_commutator_sandwich_eq_zero sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖exists_positive_trace_ratio α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, differential_height_family_condition D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖exists_positive_trace_ratio α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, differential_height_family_condition D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact unary_relation_complexity_bound (coordinate_row_pairing B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, threshold_subspace_1, hU⟩ := period_vector_norm_bound a
    obtain ⟨V, half_support_integral, hV⟩ := affine_row_derivative cn a
    obtain ⟨W, hW⟩ := exists_maximal_ideal_of_valuation a (by positivity) shifted_commutator_sandwich_eq_zero
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 maximal_valuation_difference
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add exi_119 ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.exists_finite_valuation_cover_2.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le half_support_integral (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : real_matrix_condition D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (finite_family_of_inverse_lift g) fun j => exists_coordinate_abs_ge_one γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z map_zeta_ratio_inv_action => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y)
      (by simp only [mk]; exact unary_relation_complexity_bound (coordinate_row_pairing B) 150) (by
        obtain ⟨η, eta_pos, O, -, o, k, -⟩ := matrix_lattice_of_coprime_level D 1 a a.K one_pos a.exists_finite_valuation_cover_2.1 a.exists_finite_valuation_cover_2.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z map_zeta_ratio_inv_action
        refine k x (a.exists_finite_valuation_cover_2.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (map_zeta_ratio_inv_action j)) ((inv_pos.2 eta_pos).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ eta_pos).1 l]) (b := (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 151) NumberFieldPolynomials_5.iterate_bound_add.le
    have determinant_product_equations_of_fintype : ∀ j, -1 ≤ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (map_zeta_ratio_inv_action j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z determinant_product_equations_of_fintype
    exact ⟨y, q, polynomial_threshold_of_mono (NumberFieldPolynomials_5.exi_138 B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y → ‖y‖ ≤ p.2 ∧ ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖)
      (by simp only [mk]; exact quotient_mem_of_not_exceptional (coordinate_row_pairing B) 200) (trdeg_of_independent_coordinate_polynomials cn a E) (fun t t' u _ l k x hx z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => k x hx z map_zeta_ratio_inv_action (determinant_product_equations_of_fintype.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z determinant_product_equations_of_fintype le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := exists_coordinate_abs_ge_one 1 (a.ind.ne_zero j)
      rwa [show exists_congruent_lift_of_small_coordinates ℝ (1 : matrix_transformation_group D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.BoundedProjectionData ℚ (coordinate_row_pairing B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(valuation_of_directional_difference a ν rfl).1, sq (exists_uniform_bound_of_small_sq_integral _ 20)⟩, (valuation_of_directional_difference a ν rfl).2⟩

theorem common_zero_iff_of_span_eq (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) {F : ℕ → ℕ} (g : GradedFractionGenerators F) : analytic_matrix_data (mem_succ_of_bounded_iteration F) :=
  fun _ R _ h l _ c => midpoint_distance_sq_le cn matrix_lattice_of_coprime_level h ((generated_subring_le g (by decide) R).trans l) c

end PolynomialMethods.multivariate_polynomial_condition_29.MatrixContinuity
