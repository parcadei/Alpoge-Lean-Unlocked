import P.ExistsUniformValuationBoundOfIsAlgebra_M40802
import P.PolynomialBoundOnUnitBall_M91455
import P.BallSubsetImageOfDerivBound_M65278
import P.ExistsRightInverseMinorBound_M65089
import P.ExistsUniformValuationBoundOfIsAlgebra_M68867
import P.UniformBoundOfProjectiveGenerators_M13017
import P.AlgebraicIndependentOfAdjoinEqTop_M50376

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.W
theorem logarithmic_coefficient_bound (e : ℕ) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_bound_off_small_set_transfer => h e) (e * continuity_radius) := fun p S C => polynomial_bound_on_unit_ball e p S C p.totalDegree le_rfl
theorem constant_polynomial_bound_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e : ℕ} (_ : e ≤ valuation_filtration_piece) : ∃ c : ℝ, |c| ≤ PolynomialMethods.A 1 valuation_filtration_piece ∧ PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_bound_off_small_set_transfer => h e) c := ⟨_, by
  have : 0 ≤ continuity_radius ∧ continuity_radius ≤ (12 : ℕ) := by
    rw [continuity_radius]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)), logarithmic_coefficient_bound e⟩
end finite_scale_index.W
namespace finite_scale_index.W
open Metric Complex
theorem norm_mul_pow_bound : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_condition_1 => h) 1280 := by
  intro g r n hr hg eva_108 hlo_133
  obtain ⟨h, hh, hgh⟩ := exists_holomorphic_log_on_ball g r hg eva_108
  have h_le_1245 : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, noe_100⟩ := exists_ball_deriv_control h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have h_ne_zero_1198 : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have coordinate_height_bound_one : z₁ ∈ ball z₁ t := mem_ball_self ht
  have combine_arithmetic_bounds : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have h_loc_20960 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((h_le_1245 _ (hsub (combine_arithmetic_bounds u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := ball_subset_image_of_deriv_bound (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht h_ne_zero_1198
    (fun u hu => (h_loc_20960 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(h_loc_20960 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have h_cont_63 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) noe_100 coordinate_height_bound_one (combine_arithmetic_bounds u hu)
      rw [add_sub_cancel_left] at h_cont_63
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := h_cont_63
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have h_loc_2541 : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have h_loc_497 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (combine_arithmetic_bounds u hu), by linear_combination h_loc_497⟩
  have hc := log_image_radius_le_of_fiber_bound g h r _ n (h z₁) hgh hlo_133 h_loc_2541
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end finite_scale_index.W
namespace finite_scale_index.W.IntegralPolynomials_2
open MvPolynomial Matrix
theorem number_field_valuation_norm_estimate (e : ℕ) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : siegel_family_number_field_valuation_condition => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := exi_138 h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have tez_100 : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have twm_100 : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at tez_100 twm_100 ⊢
  obtain ⟨r1, r2⟩ := exists_exponential_counting_parameters W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) com_109
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (twm_100 _ d3) _) (twm_100 _ (by omega)) (twm_100 _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast twm_100 (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, analytic_complexity_bound, IntegralLinearIndependence.mono valuation_bound_of_zero_free_polydisc r1, bounded_arithmetic_theta_mono derivation_six_eq_zero r2⟩
theorem norm_bound_of_valuation_condition {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e : ℕ} (_ : e ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 5 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : siegel_family_number_field_valuation_condition => h e) c := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, number_field_valuation_norm_estimate e⟩
end finite_scale_index.W.IntegralPolynomials_2
namespace finite_scale_index.W.PolynomialDifferentiation_2
open MvPolynomial Matrix Pointwise
open SiegelGeometry.F (Alg_100)
theorem linear_dimension_bound (e : ℕ) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : arithmetic_projector_data_comp_bound => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, le_one_sub_inv_mul⟩ := homogeneous_mem_span_of_degree_gt x (fun i => (theta_eq_iff_mem_orbit t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', exi_122, evr_100, blm_100, def_100, par_102⟩ := con_101 ((theta_eq_iff_mem_orbit x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 le_one_sub_inv_mul
  have h1 : map_aeval_eq_zero_of_ker_le l * V x * Submodule.span Alg_100 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span Alg_100 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, map_aeval_eq_zero_of_ker_le, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine chart_bound_le_of_column_choice.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (chart_bound_le_of_column_choice.2 (by simpa using a1)) le_rfl
    · exact le_one_sub_inv_mul i (Finset.mem_univ _)
  have h2 : ∀ z, map_aeval_eq_zero_of_ker_le z * Submodule.span Alg_100 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span Alg_100 (s' : Set ℂ) →
      map_aeval_eq_zero_of_ker_le (l ^ Q * z) * Submodule.span Alg_100 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span Alg_100 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, span_theta_mul_le, pow_le_span_theta_addition, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (map_aeval_eq_zero_of_ker_le l ^ Q), ← mul_pow]
    exact mul_le_mul' (iterated_finite_family_bound h1 Q) le_rfl
  have def_101 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (exists_unit_scalar_local_factorization t) (Q * (e * Q))
  obtain ⟨G, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := fin def_101 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) exi_122)
    (by simpa using Finset.mul_mem_mul a3 def_100) (h2 _ (mul_le_mul' (chart_bound_le_of_column_choice.2 evr_100) le_rfl)) (by rw [mul_assoc]; exact h2 _ par_102)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have power_growth_estimate_of_le_pow : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (theta_eq_iff_mem_orbit t _ f).2 ⟨G, symmetric_shear_conjugation, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, lift_compatibility_of_intertwining⟩
  have level_subgroup_of_matrix_and_polynomial := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at level_subgroup_of_matrix_and_polynomial
  refine exists_uniform_valuation_bound_of_is_algebraic (exists_unit_scalar_local_factorization t) ?_ level_subgroup_of_matrix_and_polynomial
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem polynomial_differential_norm_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {e : ℕ} (_ : e ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 3 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : arithmetic_projector_data_comp_bound => h e) c := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, linear_dimension_bound e⟩
end finite_scale_index.W.PolynomialDifferentiation_2
namespace finite_scale_index.W.DifferentialMeasure_1
open MvPolynomial MeasureTheory ValuedFieldIntegration
open SiegelGeometry.F (Alg_100)
theorem absolute_derivative_bound (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (tb : valued_field_descent) (e : ℕ) {c : ℝ} (hc : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_bound_off_small_set_transfer => h e) c) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_differentiation_condition_1.intermediate_field_valuation_condition_19 => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent Alg_100 t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := exists_polynomial_family aut t ht' k a hi
  have := differential_coefficient_eval
  have := scaled_observable_family (Fin e) Alg_100
  obtain ⟨m1, -, dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map Alg_100.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp Alg_100.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map Alg_100.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using ad_cube_apply_eq_ad_apply),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (dot_product_singleton_words m).map Alg_100.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine exists_bounded_specializations t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom Alg_100.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := number_field_polynomial_data_2 z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (valuation_comparison_comap_1 hG ψ p1 p2)⟩, (pow_one _).symm.trans projection_eq_of_bracket_eq_zero⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval_dehomogenize_2] at hy
    have h2 := (hG (map Alg_100.subtype (dehomogenize_ne_zero_of_is_homogeneous ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : Alg_100).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeff_dehomogenize_of_mem_support (dot_product_singleton_words m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp Alg_100.subtype with hσ
  have mul_vec_eq_zero_of_det_ne_zero : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine uniform_bound_of_projective_generators (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, -, mixed_sum_le_cube⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ eight_mul_sq_le_add_three_cube hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have triple_mul_le_cube : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast power_growth_estimate_of_le_pow
  rw [← norm_pow, mul_assoc]
  refine (IntegralCoordinates_3.coordinate_derivative_of_simple_root _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (dehomogenize_ne_zero_of_is_homogeneous ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) mul_vec_eq_zero_of_det_ne_zero
    fun y mixed_anticommutator_eq_scaled_delta y2 => by
      obtain ⟨φ, hφ⟩ := exists_ring_hom_extension_of_integral_2 aut (eval₂Hom Alg_100.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨mixed_anticommutator_eq_scaled_delta, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval_dehomogenize_2, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := mixed_sum_le_cube z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval_dehomogenize_2, ← eval_dehomogenize_2]
        exact hφ _))
      have transpose_mul_form_eq_form_mul : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← projection_eq_of_bracket_eq_zero, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (transpose_mul_form_eq_form_mul ▸ mixed_anticommutator_eq_scaled_delta) (transpose_mul_form_eq_form_mul ▸ fun h => y2 (Or.inl h))) N
  have h3 := derivation_height_gap_bound ((polynomial_bound_by_sixth_power m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval_dehomogenize_2, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (dehomogenize_ne_zero_of_is_homogeneous ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (total_degree_dehomogenize_le (polynomial_bound_by_sixth_power m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left power_growth_estimate_of_le_pow _)
  have abv_100 := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 abv_100 ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at abv_100
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem differential_square_sum_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (tb : valued_field_descent) {e : ℕ} (l : e ≤ valuation_filtration_piece) : ∃ c : ℝ, |c| ≤ PolynomialMethods.A 1 valuation_filtration_piece ∧ PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_differentiation_condition_1.intermediate_field_valuation_condition_19 => h e) c :=
  let ⟨c, a, b⟩ := constant_polynomial_bound_1 definable_vector_combination l; ⟨_, (abs_abs c).trans_le a, absolute_derivative_bound aut tb e b⟩
end finite_scale_index.W.DifferentialMeasure_1
namespace finite_scale_index.W.JacobianMeasure
open MvPolynomial MeasureTheory
open SiegelGeometry.F (Alg_100)
theorem integral_height_majorant (tb : valued_field_descent) {c : ℝ} (hc : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : valuation_extension_condition_1 => h) c) (e : ℕ) : PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : general_position_obstruction => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases pair_eq_code_of_equality : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [pair_eq_code_of_equality, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, map_ring_bifiltration_exp_mul_exp⟩ := hypersurface_bound_of_jacobian (algebraic_independent_of_adjoin_eq_top hd) hf pair_eq_code_of_equality
  have tr := fun φ h => trdeg_of_independent_coordinate_polynomials φ σ h f t
  generalize σ.toRingHom.comp Alg_100.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have analytic_at_of_local_condition : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize int_109 : (Q + L + 2 : ℝ) = Z
  have determinant_product_equations_of_fintype : 2 ≤ Z := by linarith
  have pairing_condition_of_abs_det_le : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have spe_100 : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 projection_eq_of_bracket_eq_zero => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul analytic_at_of_local_condition, ENNReal.ofReal_le_one]
    exact sum_height_le _ _ _ _ e determinant_product_equations_of_fintype q0 (Nat.cast_nonneg _) pairing_condition_of_abs_det_le (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (is_term_conditional_prod (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 projection_eq_of_bracket_eq_zero h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft Alg_100 (Fin e) F = q at hG map_ring_bifiltration_exp_mul_exp
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact differentiable_eval_single_perturbation σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    projection_eq_of_bracket_eq_zero ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) Alg_100 →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (map_ring_bifiltration_exp_mul_exp χ h).1⟩, (map_ring_bifiltration_exp_mul_exp χ h).2⟩
  have h2 := analytic_comp_along_curve hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le determinant_product_equations_of_fintype) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact dyadic_degree_bounds _ _ _ _ _ _ determinant_product_equations_of_fintype (Nat.cast_nonneg _) pairing_condition_of_abs_det_le (by exact_mod_cast spe_100) h2
theorem exists_number_field_growth_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (tb : valued_field_descent) {e : ℕ} (_ : e ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 3 valuation_filtration_piece, PolynomialMethods.polynomial_differential_condition_11.norm_sq_mul_pow_le_sum_of_squares (fun h : general_position_obstruction => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, integral_height_majorant tb norm_mul_pow_bound e⟩
end finite_scale_index.W.JacobianMeasure
