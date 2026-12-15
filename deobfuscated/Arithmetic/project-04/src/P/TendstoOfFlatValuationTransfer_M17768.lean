import P.ScaleDominates_M61470

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.PolynomialSpan_2.C
open IntermediateField Set Submodule UniformPoints_1.C
open UniformBounds_1 (Box)
open Fintype (card)

theorem exists_exponential_counting_parameters {n d m B t : ℕ} (constantZero_1 : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem tendsto_of_flat_valuation_transfer (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) (compact_chart_density_gluing : UniformPoints_1.C.padic_complex_absolute_value_condition) (valuation_specialization_of_local_global_data : UniformPoints_1.C.scaled_span_pow_le_power_span) (fib : UniformPoints_1.C.analytic_continuation_hypothesis_1) (exists_bounded_specializations : UniformPoints_1.C.projective_box_power_comparison) (minimal_prime_eq_ker_aeval : UniformPoints_1.C.siegel_family_number_field_valuation_condition_1) : UniformPoints_1.C.number_field_mv_polynomial_condition := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E finite_of_separating_valuations ty even_coordinate_form _ μ l F _ _ _ _ projective_realization_bound bounded_analytic_chart_of_prime m0 group_action_of_lie_data lw d B t w N pol_113 total_degree_aeval_le_sq exi_145 constantZero_1 hp wei_121 wt uniform_arithmetic_bounds
  have mul := fun c c' => ((compact_chart_density_gluing k K M σ z D y E finite_of_separating_valuations ty even_coordinate_form μ l group_action_of_lie_data lw).1 c c').2
  replace valuation_specialization_of_local_global_data := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => valuation_specialization_of_local_global_data k K M σ z D y E finite_of_separating_valuations ty even_coordinate_form μ l F projective_realization_bound bounded_analytic_chart_of_prime m0 group_action_of_lie_data lw
  have mono : ∀ c c', c ≤ c' → power_span D μ y c ≤ power_span D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ c j, power_span D μ y c ^ (j + 1) ≤ power_span D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((scaled_ratio_mem_valuation_subring k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (power_span D μ y c : Set M) N →
      Box k F (power_span D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j eventually_eq_of_equal_invariants h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero eventually_eq_of_equal_invariants.ne'
    exact up F _ _ N' ((exists_uniform_valuation_bound_of_is_algebraic c j).trans (mono _ _ h')) (((scaled_ratio_mem_valuation_subring k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := valuation_specialization_of_local_global_data F (2 * t) w wei_121 (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl uniform_arithmetic_bounds)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (total_degree_aeval_le_sq.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := exists_bounded_specializations k K M σ z D y E finite_of_separating_valuations ty even_coordinate_form μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (pol_113 a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (exists_exponential_counting_parameters (d := 0) (m := 0) constantZero_1 t0 exi_145 (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := fib k K M σ z D y E finite_of_separating_valuations ty even_coordinate_form μ l F projective_realization_bound bounded_analytic_chart_of_prime m0 group_action_of_lie_data lw d B (hp d rfl) exi_145 total_degree_aeval_le_sq
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 transpose_mul_form_eq_form_mul
  obtain ⟨θ, exists_theta_ne_zero, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : UniformBounds_1.extension_valuation_condition F M := even_coordinate_form.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', specialize_bivariate_coeffs_2, -⟩ := (exists_homogeneous_of_bounded_polynomial F M fg _ f projection_eq_of_bracket_eq_zero).1
  have evr_100 := minimal_prime_eq_ker_aeval F M fg _ f D' specialize_bivariate_coeffs_2 (w * (w' + 1)) _ θ exists_theta_ne_zero (by rwa [Fintype.card_fin, mul_left_comm])
  have blm_100 := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl uniform_arithmetic_bounds
  have def_100 := up M _ _ _ (mul _ _) (((scaled_ratio_mem_valuation_subring k F M _ _).2 blm_100).2.2 M _ evr_100)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ wei_121)
  obtain ⟨m', a, c⟩ := exists_bounded_specializations k K M σ z D y E finite_of_separating_valuations ty even_coordinate_form μ _ m0 ((valuation_specialization_of_local_global_data M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) def_100)).1 Function.surjective_id)
  exact ⟨m', a.trans (exists_exponential_counting_parameters constantZero_1 t0 exi_145 p1), c⟩
end UniformPoints_1.PolynomialSpan_2.C
