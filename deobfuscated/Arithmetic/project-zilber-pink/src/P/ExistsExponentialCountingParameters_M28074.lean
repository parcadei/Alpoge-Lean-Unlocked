import P.ExistsAlgClosedValuationExtension_M22063

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance}
theorem admissible_of_hypersurface_root {D : IsHypersurfacePresentation} {U₀} (h : Top.hypersurface_root_condition D U₀) : Top.is_admissible_form D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem lt_prime_of_factorial_dvd {p c r : ℕ} (v : Pad_200 p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem prime_condition_of_extension_1 (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (x : Ext S) : number_field_valuation_bound_9 S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, exi_138⟩ := x.transcendence_basis_specialization_step.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, transcendence_basis_specialization_step⟩ := x.transcendence_basis_specialization_step.2.1 D (admissible_of_hypersurface_root s) r₀ r2
  obtain ⟨_, g_of_lefschetz_and_symmetric_operators⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, tendsto_inv_pow_at_top_zero, -, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k η hi hh
  obtain ⟨_, st⟩ := con_101 exists_monic_division_degree_bound ne mul_le_small_rpow log h_loc_23459 D l
  obtain ⟨_, pl⟩ := exists_alg_closed_valuation_extension (differential_span_of_derivation_stability x.ar.2.1) h_loc_9632
  have := hi.2.1
  have analytic_at_of_local_condition := (Fact.out : l.Prime).pos
  have o : NumberFieldGenerationBounds (K R (l ^ 2 * (9 * r₀)) ⊓ (BoundedAnalyticChart (IntermediateField.adjoin ℚ {ζ})).subgroupOf (BoundedAnalyticChart k)) := (generation_bounds_of_level_pos R (by positivity)).log_quadratic_bound
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (filtration_mono (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.exists_common_coordinate_indexing h_loc_9632)
  obtain ⟨k', _, o'⟩ := (o.log_quadratic_bound (generation_bounds_of_level_pos R (pow_pos analytic_at_of_local_condition j))).mono le_one_sub_inv_mul
  obtain ⟨r', r1, u⟩ := exists_positive_chart_radius h_loc_9632 (k ⊔ k')
  replace u := valuation_parameter_of_dvd u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, evr_100, blm_100, def_100, par_102, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => bounded_analytic_chart_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (bounded_analytic_chart_antitone le_sup_right (u q O σ a b c d))
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, dot_product_singleton_words⟩ := mul_mem a1 (a2 evr_100)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (by omega) mk).1 (filtration_mono ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (par_102 ▸ mem_stabilizer_iff_1.1 dot_product_singleton_words _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (g_of_lefschetz_and_symmetric_operators p w (mt (fun d => (d.mul_right _).mul_left _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 (g₁ * g).2)) (par_102 ▸ mk)
  have t := adjoint_transform_sub_valuation_le D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W, -, tez_100, twm_100, analytic_tensor_entry, -⟩ := t l (by omega)
  obtain ⟨W', -, invariant_period_coefficient, h_le_6298, exponent_table, -⟩ := t 3 (by omega)
  refine (iterate_two_pow_le_ack g evr_100 ε e τ hτ).trans ?_
  rw [one_mul, ← coordinate_bound_pow_invariant v.κ mul_le_small_rpow log (filtration_mono (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 transcendence_basis_specialization_step.frob.1) one_pos), coordinate_bound_of_automorphism_pow _ h_loc_23459 tez_100 twm_100 analytic_tensor_entry e,
    ← coordinate_bound_of_automorphism_pow i h_loc_23459 invariant_period_coefficient h_le_6298 exponent_table e]
  exact top.2 ε e _ (pow_mem (filtration_mono (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem exists_integral_tuple_nonvanishing (x : number_field_valuation_property S) {D : IsHypersurfacePresentation} (s : Top.is_admissible_form D) : ∃ c : ℕ, ∀ {y k η} (R : PrimeAnalyticFamily (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).GeneratedFunctionAlgebra k y →
    (S.C D).arithmetic_point_condition k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, action_order_condition r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b is_compatible_lie_extension p q => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod_1 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendsto_inv_pow_at_top_zero o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_level_iff_period_congruence (pow_pos is_compatible_lie_extension j) m).2 (h _ q O σ γ (pow_pos is_compatible_lie_extension j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, is_compatible_lie_extension.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_stabilizer_iff_1.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_add_abs_le_pow_succ (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_bound_of_le q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd is_compatible_lie_extension N.prod_primeFactors_dvd) _)
theorem exists_exponential_counting_parameters (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => pow_bound_of_le (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (mul_le_pow_add_of_le x (I.trans (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x a') (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x a)
    (mul_le_pow_add_of_le x (pow_bound_of_le N n) (pow_bound_of_le N n'))))) d) (abs_add_abs_le_pow_succ x s (abs_add_abs_le_pow_succ x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem valuation_condition_of_degree_bounds (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) : valuation_condition_of_ext S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := con_101 exists_monic_division_degree_bound ne mul_le_small_rpow log h_loc_23459 D 3
  obtain ⟨a', st'⟩ := con_101 exists_monic_division_degree_bound ne mul_le_small_rpow log h_loc_23459 D' 3
  obtain ⟨b, matrix_map_mul_1⟩ := exists_integral_tuple_nonvanishing x.transcendence_basis_specialization_step.2.2.2.2.2 s
  obtain ⟨b', h_arg_4105⟩ := exists_integral_tuple_nonvanishing x.transcendence_basis_specialization_step.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := exists_alg_closed_valuation_extension (differential_span_of_derivation_stability x.ar.2.1) h_loc_9632
  refine (exists_exponential_counting_parameters a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 is_compatible_lie_extension tendsto_inv_pow_at_top_zero u m m' => ?_
  have := h1.2.1
  have eta_pos := h2.1
  have analytic_at_of_local_condition := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast is_compatible_lie_extension
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have cubic_parameter_bound : 3 ≤ X := by linarith
  have eight_mul_sq_le_add_three_cube : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact mul_le_pow_add_of_le (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := matrix_map_mul_1 R _ X h1 h2 M0 (by linarith) eight_mul_sq_le_add_three_cube
  obtain ⟨t', matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := h_arg_4105 R' _ X h3 h4 M0 (by linarith) eight_mul_sq_le_add_three_cube
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (filtration_mono (dvd_mul_right _ _)) (filtration_mono (dvd_mul_right _ _))
  have op := fun j => (generation_bounds_of_level_pos R (pow_pos M0 j)).log_quadratic_bound (generation_bounds_of_level_pos R' (pow_pos M0 j))
  have exists_continuous_polynomial_divided_difference : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (congruence_index_ne_zero_and_le R M0).1 (congruence_index_ne_zero_and_le R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (filtration_mono (dvd_pow_self _ (by omega))) (filtration_mono (dvd_pow_self _ (by omega)))) (inf_le_left.trans (filtration_mono (exists_continuous_polynomial_divided_difference _ _ (by omega))))) iterate_two_pow_le_ack
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, evr_100, B, blm_100, j', def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).exists_common_coordinate_indexing h_loc_9632)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (filtration_mono (exists_continuous_polynomial_divided_difference j' _ (by omega))))).trans auxiliary_height_bound
  obtain ⟨p, v, g, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (def_100 _ (mul_mem m1 (le (a2 evr_100)))) (by positivity)
    ((op _).mono s2) (valuation_parameter_of_dvd u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      valuation_of_lie_reduction_1 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have dot_product_singleton_words := mul_mem evr_100 (blm_100 c1)
  have ad_cube_apply_eq_ad_apply := mul_mem m1 (le (a2 dot_product_singleton_words))
  have number_field_polynomial_data_2 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 dot_product_singleton_words)
  rw [← mul_assoc] at ad_cube_apply_eq_ad_apply
  refine ⟨p, v, _, c2, integer_ring_criterion_of_saturation, mt (·.mul_right _) curve_point_vanishing_of_fiber_hypotheses, ⟨ad_cube_apply_eq_ad_apply.1, mul_assoc _ g₂ g ▸ iterate_ack_le_higher_ack _ dot_product_singleton_words⟩, ⟨ad_cube_apply_eq_ad_apply.2, polynomial_matrix_data_1 g c1⟩,
    period_growth_iff_inv_mul_mem.2 (filtration_mono (dvd_mul_left _ _) number_field_polynomial_data_2.1), period_growth_iff_inv_mul_mem.2 (filtration_mono (dvd_mul_left _ _) number_field_polynomial_data_2.2), curve_point_bound_of_auxiliary_bounds.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) eight_mul_sq_le_add_three_cube (by linarith) t1 integral_base_of_positive_level ?_
  exact_mod_cast par_102.trans (Nat.mul_le_mul_left _ (le_one_sub_inv_mul.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (congruence_index_ne_zero_and_le R M0).2 (congruence_index_ne_zero_and_le R' M0).2)))))
end finite_scale_index.integral_polynomial_hypothesis.B
