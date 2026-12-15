import P.ValuationExtensionOfLocal_M75002
import P.QuadraticFormLeOfWronskianBound_M63864
import P.StageBoundMono_M44305

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.D ArithmeticAlgebra.ideal_tuple_condition
open finite_scale_index.fib_100.coordinate_neighborhood (exists_differential_span_certificate_1)
open SiegelGeometry (power_series_order_ideal)
open PolynomialMethods (Adj_101 HeightGrowthBounds ReductionCompatible GradedFractionGenerators mem_succ_of_bounded_iteration)
open PolynomialMatrix_4 (E Le)
open differentiable_function_integral_estimate.S (exists_bounded_conjugate_cocharacter chart_linear_comp_eq_transition)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images
variable {F : ℕ → ℕ} {D : IsHypersurfacePresentation} {R R' : ℕ}

theorem linearized_chart_bound (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : EmbeddingWeightHypotheses)
include a
theorem reduction_compatible_of_inverse_le {P c y} (s : Adj_101 R P) (h : D.CompatibleValuationFamily P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : ReductionCompatible D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, valuation_family_coefficient_transfer a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem polynomial_bound_of_arithmetic_valuation (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (G : GradedFractionGenerators F) : polynomial_specialization_condition_6 F := by
  have up : ∀ {R k y}, PolynomialMatrix_4.ContainsSpecialLinear_1 R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (PolynomialMatrix_4.con_101 b (l.mono o)).trans (special_linear_of_iterate G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .exists_exponential_counting_parameters
  have power_growth_estimate_of_le_pow : ∀ {R}, Le 0 R 2 := .exists_exponential_counting_parameters
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 determinant_product_equations_of_pos t => ?_⟩
  · have local_pair_relation : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (differentiable_function_integral_estimate.S.ad (A s.2.1.1) (A s'.2.1.1)).hei_100 (by simp)
    have nu := up s.1 (exists_bounded_conjugate_cocharacter (differentiable_function_integral_estimate.S.ad (chart_linear_comp_eq_transition ce power_growth_estimate_of_le_pow) n1) (A le_rfl)) (by norm_num)
    refine reduction_compatible_of_inverse_le a (P := ⟨fib_100.block_diagonal_adjoint e P.1 P'.1, fib_100.block_diagonal_adjoint e P⁻¹.1 P'⁻¹.1, by rw [fib_100.int_102.block_diagonal_adjoint_mul, P.mul_inv, P'.mul_inv, fib_100.int_102.block_diagonal_adjoint_one],
      by rw [fib_100.int_102.block_diagonal_adjoint_mul, P.inv_mul, P'.inv_mul, fib_100.int_102.block_diagonal_adjoint_one]⟩) (quadratic_form_le_of_wronskian_bound (fun i j => ⟨abs_block_diagonal_entry_le e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        abs_block_diagonal_entry_le e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (lt_growth_function G R).le)
      (transport_compatible_valuations a.G.f.type_a_root_relations p (one_div_pos.2 local_pair_relation) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
    have local_pair_relation : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := SiegelGeometry.polynomial_matrix_criterion_2 g (1 / R) (one_div_pos.2 local_pair_relation) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_period_height_data a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (power_series_order_ideal g × power_series_order_ideal g)) := (exists_bounded_conjugate_cocharacter (differentiable_function_integral_estimate.S.ad (A hg) (A hg)) (differentiable_function_integral_estimate.S.ad (A hg) (A hg))).hei_100 (by simp)
    have nu := up s2.1 (exists_bounded_conjugate_cocharacter (exists_bounded_conjugate_cocharacter (differentiable_function_integral_estimate.S.ad (exists_bounded_conjugate_cocharacter power_growth_estimate_of_le_pow (A hg)) power_growth_estimate_of_le_pow) (differentiable_function_integral_estimate.S.ad (chart_linear_comp_eq_transition cg power_growth_estimate_of_le_pow) n1)) (chart_linear_comp_eq_transition (Le.measure_singleton_eq_zero (j := 0) le_rfl) power_growth_estimate_of_le_pow)) (by norm_num)
    refine reduction_compatible_of_inverse_le a (quadratic_form_le_of_wronskian_bound (orbit_approximation_of_entry_bound (x := R) P fun k i => ?_) (up s2.1 (differentiable_function_integral_estimate.S.ad (exists_bounded_conjugate_cocharacter (A s2.2.1.1).norm_group_error_le
      (chart_linear_comp_eq_transition (differentiable_function_integral_estimate.S.ad (A le_rfl) n1) (A s2.2.1.1))) (differentiable_function_integral_estimate.S.ad (A le_rfl) n1)) (by norm_num))) (definable_formula_exists_arrays _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := bracket_quadratic_form_le k i
      obtain ⟨Q, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := determinant_product_equations_of_pos i p q
      rw [fib_100.coordinate_neighborhood.linear_combination_single_one] at parameter_product_le_1
      have := (arithmetic_valuation_condition_holds R (algebraMap ℚ ℂ (b i p q)) ⟨Q, def_101, ist_100, matrix_criterion_of_valuation_reduction, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ parameter_product_le_1).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem list_evaluation_eq_dot_product : polynomial_elimination_hypothesis_5 F := by
  rintro ms count_le_succ_height_mul_pi G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, abv_100⟩
  have local_pair_relation : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (lt_growth_function G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 local_pair_relation) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, evr_100, blm_100, def_100⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((count_le_succ_height_mul_pi _ _ _ (finite_scale_index.L.lie_compatible_of_small_range h3.2)).2.1 N').1 abv_100
  have tez_100 := (red B.E _ (linearized_chart_bound mul_vec_eq_zero_of_det_ne_zero (f1.trans (lt_growth_function G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.prod_map_permuted_ratio (linearized_chart_bound s2 f1) (linearized_chart_bound s1 f1)
    (r2 g _ _ _ R _ B.real_bound_of_theta_relations (by omega) s2 determinant_product_equations_of_pos h1.2.1) (reduction_compatible_of_inverse_le a (quadratic_form_le_of_wronskian_bound u f1) v (one_div_pos.2 local_pair_relation) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (finite_scale_index.L.lie_compatible_of_small_range h3.2) hw
  have e1 : 3 ^ e ≤ mem_succ_of_bounded_iteration F R := (PolynomialMatrix_4.con_101 s1.1 ((chart_linear_comp_eq_transition (Le.exists_exponential_counting_parameters (j := 0)) (Le.measure_singleton_eq_zero (j := 0) he)).mono (by norm_num))).trans
    ((special_linear_of_iterate G (m := 0) s1.1 le_rfl).trans (iterate_le_iterate_of_le_1 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ mem_succ_of_bounded_iteration F R := iterate_le_iterate_of_le_1 G (m := 3) (by norm_num) R
  have spe_100 : 2 ≤ mem_succ_of_bounded_iteration F R := le_trans (le_trans (by norm_num) s1.1) (iterate_le_iterate_of_le_1 G (m := 0) (by norm_num) R)
  have finite_prime_condition_of_max_valuation_diff := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize mem_succ_of_bounded_iteration F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 finite_prime_condition_of_max_valuation_diff
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (evr_100 _ _ _).1) fun x => k _ _ 2 ((tez_100 _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 spe_100,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans blm_100.symm,
    ⟨L, fun k i j => y _ (evr_100 k i j).2, def_100⟩, N', hw⟩
end ArithmeticAlgebra.C
