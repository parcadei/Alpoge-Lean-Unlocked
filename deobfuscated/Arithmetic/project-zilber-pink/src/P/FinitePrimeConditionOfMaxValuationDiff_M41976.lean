import P.SpecializeRenameEqAevalMap_M53268

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMap
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric Filter Topology K lie_matrix_subgroup.Int_100
open holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {R b : ℕ}

def CompatibleTorsionAction (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.exists_exponential_summability y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.exists_exponential_summability D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.exists_exponential_summability y *ᵥ x)
theorem finite_prime_condition_of_max_valuation_diff : ∀ᶠ u in atTop, CompatibleTorsionAction c u := by
  obtain ⟨K, -, h⟩ := exists_column_choice_for_det_product c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.pow_mul_mem_of_span_mul_le) (hC _ m.pow_mul_mem_of_span_mul_le)).trans l'), fun η k k' => ?_⟩
  exact m'.field_range_le_of_ratios_generate ▸ h v η (m.smooth_transition_chain_rule ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem analytic_complexity_bound {s : Sc} [ProductCoordinateModel complex_series_value s] [DomainScaleBound s D 0] [K.BoundedProjectionData ℝ s c.B 1] : PointedDifferentialAlgebra (s.arithmetic_function_family_of_intertwining 99) (CompatibleTorsionAction c) := by
  unfold CompatibleTorsionAction
  exact unary_relation_complexity_bound s 99

theorem con_101 {K : ℝ} (K0 : 0 < K) (h : CompatibleTorsionAction c K) (β : ℂ → complex_coordinate_condition D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (ana_103 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨a, ha, e⟩ := trdeg_of_independent_coordinate_polynomials (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := analytic_on_complex_ball.P.finite_family_inv ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mul_vec_mul_vec_and_converse ha.1 _).1
  have k := fun u hu => h _ _ _ (chart_graph_mem holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1) (chart_graph_mem (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((fib_100.Ab.abs_val_form_le c L.lie_norm_bound L.lie_matrix_norm_bound ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials F _).comp (ana_103 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqv_mul_vec ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (inv_mul_vec_mul_vec_and_converse ha.1 _).2] at this

open H (Eqv) in
theorem value_direct_sum_ge_log_card {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → complex_coordinate_condition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : analytic_ball_equivalence_bound D c := fun β z R m ana_103 t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have galois_valuation_estimate : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [galois_valuation_estimate] at l hn ⊢
  have wei_121 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact equiv_one_refl
  | succ k ih =>
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) wei_121
    have mul_106 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have tendsto_inv_pow_at_top_zero : 0 < r := by linarith
    have local_pair_relation : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, galois_valuation_estimate]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (ana_103.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ tendsto_inv_pow_at_top_zero]; linarith)
    rw [add_sub_cancel_left] at this
    have := equiv_trans_1 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqv_mono (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self tendsto_inv_pow_at_top_zero))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div tendsto_inv_pow_at_top_zero.ne', div_le_div_iff₀ tendsto_inv_pow_at_top_zero r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ tendsto_inv_pow_at_top_zero.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem analytic_bound_of_height_growth_1 (h : HeightGrowthBounds D R) (l : A 208 R ≤ b) : analytic_ball_equivalence_bound D b := by
  obtain ⟨c, a⟩ := small h
  have h' := height_growth_bounds_mono_1 h (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl (j := 106))
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing h'.1
  have : DomainScaleBound (coordinate_row_pairing h'.1) D 0 := ⟨h'⟩
  have := bounded_projection_succ (s := coordinate_row_pairing h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations h.1 (a := 1) (by omega))
  refine value_direct_sum_ge_log_card (mul_pos K0 K0) (con_101 c K0 (prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 h'.1 (j := 99)) (analytic_complexity_bound c (s := coordinate_row_pairing h'.1)) (finite_prime_condition_of_max_valuation_diff c) (by rw [NumberFieldPolynomials_5.iterate_bound_add, NumberFieldPolynomials_5.iterate_bound_add]))) ?_
  exact_mod_cast (o097893 (coordinate_row_pairing h.1) (2 * ((coordinate_row_pairing h.1).arithmetic_function_family_of_intertwining 206 * (coordinate_row_pairing h.1).arithmetic_function_family_of_intertwining 206)) 208).trans l
theorem differential_of_graded_generators {F : ℕ → ℕ} (g : GradedFractionGenerators F) : local_valuation_condition_5 (mem_succ_of_bounded_iteration F) := fun _ R _ h l => analytic_bound_of_height_growth_1 h ((generated_subring_le g (n := 99) (by omega) R).trans l)

end PolynomialMethods.multivariate_polynomial_condition_29.AnalyticMap
