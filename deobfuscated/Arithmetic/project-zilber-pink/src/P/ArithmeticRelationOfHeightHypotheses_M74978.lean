import P.MatrixConditionOfTrace_M03261
import P.ExistsMatrixEntryBoundOfTraceLe_M22545
import P.MatrixExtensionConditionHolds_M62156
import P.FieldMatrixBoundOfCurveEstimates_M45233
import P.AnalyticConditionOfTraceNondegenerate_M67687
import P.ComplexMatrixReductionConsequences_M04322

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem arithmetic_relation_of_height_hypotheses (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) (local_valuation_bound_holds_2 : valuation_esymm_at_threshold_card) : PolynomialMatrix_4.arithmetic_analytic_bound_of_theta_frame := by
  intro g M R₀ hR hκ hM h_loc_3178 pairing_bound_of_geometric_decay lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (99 * r) R₀ ∧ ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ → Module.finrank ℚ (subobject_of_weighted_submodule τ) < r →
      ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, complex_linear_part_basis⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := nat_le_pow_of_real_bound a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, PolynomialMatrix_4.refinement_le_next hR (by
        rw [complex_linear_part_basis]; have := PolynomialMatrix_4.term_le_fibre_bound (99 * r) R₀; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun τ k hk hr => ?_⟩
      clear β
      have e := (continuous_polynomial_of_lie_reduction g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, valuation_eq_uniformizer_pow_2, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := pairing_bound_of_geometric_decay τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((continuous_polynomial_of_lie_reduction g τ hk.1).2.2.2.2 𝔫 valuation_eq_uniformizer_pow_2 nm nn) nm n0 nd
        obtain ⟨N₁, c1, evr_100⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast evr_100).trans
          (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (upper_half_plane_relation g ℚ) + 1)
  replace β := β.trans (PolynomialMatrix_4.refinement_le_second_stage (PolynomialMatrix_4.valuation_comparison_of_relations hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ PolynomialMatrix_4.E 3 R₀ := PolynomialMatrix_4.con_101 (k := 2) hR (by have := PolynomialMatrix_4.exists_alg_hom_of_relations 2 h_loc_3178; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, scaled_product_le⟩ := local_valuation_bound_holds_2.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subobject_of_weighted_submodule τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (continuous_polynomial_of_lie_reduction g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (PolynomialMatrix_4.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem matrix_submodule_lie_reduction (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (finite_bound_of_coefficient_norm : integral_extension_condition_3) (d2 : real_regularity_at) (d0 : MatrixSubmoduleGeometry.padic_field_derivation) (d3 : MatrixSubmoduleGeometry.number_field_extension_property) (integral_polynomial_hypothesis_of_aux_conditions : MatrixSubmoduleGeometry.matrix_extension_condition)
    (le_one_sub_inv_mul : height_condition) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (g2 : weierstrass_series_ideal) (lift_compatibility_of_intertwining : assemble_complex_blocks) (level_subgroup_of_matrix_and_polynomial : level_subgroup) (polynomial_bound_of_joint_filtration : PolynomialMatrix_4.analytic_height_condition) (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) (matrix_bound_of_auxiliary_estimates : reduced_period_coefficient_family_bound) {g M R₀ : ℕ}
    (G : PolynomialMatrix_4.Num_100 g M R₀) : ∃ e, e ≤ PolynomialMatrix_4.E 15 R₀ ∧ PolynomialMatrix_4.graded_analytic_condition g M e := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, hcR, B, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  have hM := G.field_tower_polynomial_criterion.1
  have g1 := equivariant_coordinate_lift le_one_sub_inv_mul finite_bound_of_coefficient_norm c2 hM G.field_tower_polynomial_criterion.2.1 B G.exists_independent_descent
  generalize relation_witness_subsets g M = 𝒯 at B
  replace polynomial_bound_of_joint_filtration := polynomial_bound_of_joint_filtration g M R₀ G
  rw [← aeval_tower_eq_eval_map] at polynomial_bound_of_joint_filtration
  obtain ⟨m, rfl⟩ := G.field_tower_polynomial_criterion.2.1
  obtain ⟨C, assemble_modular_levels⟩ : ∃ C : ℝ, C = PolynomialMatrix_4.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_le_6287, hn⟩ : ∃ n : ℕ, n ≤ PolynomialMatrix_4.E 5 R₀ ∧ |C| + (g + Fintype.card (power_series_order_ideal g)) < 2 ^ n := ⟨_, le_rfl,
    PolynomialMatrix_4.lt_two_pow_of_le (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 4) hR (by rw [assemble_modular_levels]; have := le_refl (PolynomialMatrix_4.E 4 R₀); have := PolynomialMatrix_4.up (k := 4) (PolynomialMatrix_4.card_order_ideal_le hR hκ); have := PolynomialMatrix_4.exists_alg_hom_of_relations 4 hκ; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))⟩
  rw [← assemble_modular_levels] at polynomial_bound_of_joint_filtration
  obtain ⟨κ, h_le_977, matrix_bound_of_auxiliary_estimates⟩ := matrix_bound_of_auxiliary_estimates g c c0 R₀ hR hκ hcR
  obtain ⟨a, h_le_4920, integral_polynomial_hypothesis_of_aux_conditions⟩ := integral_polynomial_hypothesis_of_aux_conditions (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_4920
  suffices h : ∀ (τ : WittCoordinateLift g) k η, Med_100 c τ → GeneratedFunctionAlgebra (4 * m) k τ → arithmetic_point_condition (4 * m) k τ η → ∃ N, BoundedCoefficientFamily τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, PolynomialMatrix_4.con_101 (k := 14) hR (by have := PolynomialMatrix_4.up (k := 14) h_le_6287; have := PolynomialMatrix_4.up (k := 14) h_le_4920; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (level_subgroup_of_matrix_and_polynomial g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, inverse_action_action exists_square_decomposition_of_quartic γ hk.1 ▸ (level_subgroup_of_matrix_and_polynomial g γ⁻¹ _).1 N cN, hN⟩
  clear h_le_6287 h_le_977 h_le_4920 assemble_modular_levels aeval_tower_eq_eval_map hcR hκ hR G
  intro τ k η hr hk hh
  have blo_104 := polynomial_bound_of_joint_filtration τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (continuous_polynomial_of_lie_reduction g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (count_le_succ_height_mul_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (finite_bound_of_coefficient_norm g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_imaginary_unit m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.1 g (d2 g τ hk.1)) hI eta_pos (fun c => by
    have : (s • complex_series_value τ) (MatrixSubmoduleGeometry.mat_110 c) = s * number_field_evaluation_estimate (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [number_field_evaluation_estimate, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [MatrixSubmoduleGeometry.mat_110]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_loc_19278 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := integral_polynomial_hypothesis_of_aux_conditions _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (finite_bound_of_coefficient_norm g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (blo_104 i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((lie_normalizer_reduction_1 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-complex_of_rooted_direction_system τ) _ _ t0).2.2 _ _ ((d0 _ _ (-complex_of_rooted_direction_system τ) _ s s0).2.2 _ _ fun σ hσ N is_compatible_lie_extension => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have exists_monic_division_degree_bound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (lift_compatibility_of_intertwining g σ τ u N mk is_compatible_lie_extension).1, fun ψ h i j => exists_monic_division_degree_bound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((lift_compatibility_of_intertwining g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => exists_monic_division_degree_bound.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := matrix_bound_of_auxiliary_estimates 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have valuation_bound_polynomial_eval : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have base_bound_of_witness : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd valuation_bound_polynomial_eval base_bound_of_witness ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have exists_factorial_unit_bound : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g + Fintype.card (power_series_order_ideal g) := by positivity
  refine pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 (pow_le_pow_mul_of_le_pow_1 (by positivity) (add_le_pow_add_succ_1 p2 (add_le_pow_add_succ_1 p2
    (add_le_pow_add_succ_1 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact add_le_pow_add_succ_1 p2 valuation_bound_polynomial_eval (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) base_bound_of_witness x0 (by positivity)

theorem matrix_submodule_polynomial_reduction (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (lift_of_bounded_product : PolynomialMatrix_4.arithmetic_analytic_condition_1) (finite_bound_of_coefficient_norm : integral_extension_condition_3) (le_one_sub_inv_mul : height_condition)
    (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (level_subgroup_of_matrix_and_polynomial : level_subgroup) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : matrix_finset_bound_1) (integral_base_of_positive_level : finite_matrix_hypothesis_1) (valuation_of_lie_reduction_1 : finite_prime_condition) {g M R₀ : ℕ}
    (G : PolynomialMatrix_4.Num_100 g M R₀) : ∃ e, e ≤ PolynomialMatrix_4.E 16 R₀ ∧ PolynomialMatrix_4.arithmetic_analytic_bound g M e := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, hcR, B, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  have hM := G.field_tower_polynomial_criterion.1
  have g1 := equivariant_coordinate_lift le_one_sub_inv_mul finite_bound_of_coefficient_norm c2 hM G.field_tower_polynomial_criterion.2.1 B G.exists_independent_descent
  generalize relation_witness_subsets g M = 𝒯 at B
  obtain ⟨C, A, h_le_6287, hA, lift_of_bounded_product⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ PolynomialMatrix_4.E 12 R₀ ∧ C ≤ A ∧ PolynomialMatrix_4.matrix_transform_bounds g c C :=
    ⟨_, _, le_rfl, le_rfl, lift_of_bounded_product g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, h_le_977, matrix_submodule_bound_combined⟩ := matrix_submodule_bound_combined g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, h_le_4920, integral_base_of_positive_level⟩ := integral_base_of_positive_level g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', h_le_8825, polynomial_criterion_of_valuation_reduction⟩ := T.germ_bound_of_cone_relations exists_square_decomposition_of_quartic exists_affine_fourth_power_repr polynomial_continuity_2 polynomial_matrix_data_5 lie_compatible_arithmetic_action determinant_product_equations_of_fintype level_subgroup_of_matrix_and_polynomial determinant_bounds_of_local_subgroups c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (power_series_order_ideal g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', PolynomialMatrix_4.con_101 (k := 15) hR (by have := PolynomialMatrix_4.up (k := 15) h_le_6287; have := PolynomialMatrix_4.up (k := 15) h_le_4920; have := PolynomialMatrix_4.up (k := 15) h_le_8825; have := PolynomialMatrix_4.up (k := 15) (PolynomialMatrix_4.card_order_ideal_le hR hκ); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun τ₀ k h_arg_3991 X hk₀ h_lt_852 h_le_7118 sub_const_mul_ne_zero h_arg_8788 => ?_⟩
  clear h_le_6287 h_le_977 h_le_4920 h_le_8825 aeval_tower_eq_eval_map hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((level_subgroup_of_matrix_and_polynomial g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, spe_100⟩ := lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 γ).1
  obtain ⟨𝔫, exists_alg_equiv_of_fixed_values⟩ := e1 h_arg_3991
  have cm := (e2 τ₀ hk₀.1).1
  have inu_100 := ((spe_100 _ _ exists_alg_equiv_of_fixed_values).2.2 τ₀ hk₀.1).2.1 h_lt_852
  have de := (spe_100 _ _ exists_alg_equiv_of_fixed_values).2.1 γ rfl X h_arg_8788
  have exists_valuation_comparison_family := (spe_100 _ _ cm).1
  have fn := (spe_100 _ _ exists_alg_equiv_of_fixed_values).1
  rw [← (exists_square_decomposition_of_quartic g).1] at cm inu_100 exists_valuation_comparison_family
  have back := fun N h => inverse_action_action exists_square_decomposition_of_quartic γ hk₀.1 ▸ (level_subgroup_of_matrix_and_polynomial g γ⁻¹ (arithmeticAction_1 γ.1 τ₀)).1 N h
  have exists_uniform_adjoint_residual_bound : exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension γ⁻¹.1 = 1 := mul_eq_one_comm.1 (inverse_matrix_mul_self γ)
  have le : 𝔫 ≤ subobject_of_weighted_submodule (arithmeticAction_1 γ.1 τ₀) := fun Y hY => by
    have e : exists_derivation_over_algebraic_extension γ.1 * (exists_derivation_over_algebraic_extension γ⁻¹.1 * Y * exists_derivation_over_algebraic_extension γ.1) * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv exists_uniform_adjoint_residual_bound, ← mul_assoc, ← mul_assoc, exists_uniform_adjoint_residual_bound, one_mul, mul_assoc, exists_uniform_adjoint_residual_bound, mul_one]
    exact e ▸ (cm _).1 (h_le_7118 ((exists_alg_equiv_of_fixed_values _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine sub_const_mul_ne_zero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (upper_half_plane_relation g ℚ)
  generalize arithmeticAction_1 γ.1 τ₀ = τ at *
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := lift_of_bounded_product 𝔫 τ X hr inu_100.1 de
  obtain ⟨τ₁, w, block_perturbation_estimate⟩ := t1 g 𝔫 τ X _ inu_100.1 de.1 (complex_coordinate_components _).1 (complex_coordinate_components _).2
  obtain ⟨S, cS, hS⟩ := matrix_submodule_bound_combined τ X (Fintype.card (power_series_order_ideal g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_square_bound v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (wed_100 p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := integral_base_of_positive_level τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨h_arg_8307, t', τ', u', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk inu_100 de w block_perturbation_estimate
    obtain ⟨δ, hδ⟩ := red τ' le_one_sub_inv_mul.tgt
    exact ⟨τ', u', δ, le_one_sub_inv_mul, hS h_arg_8307 t' τ' δ a1 a2 a3 iterate_two_pow_le_ack (by rw [iterate_ack_le_higher_ack]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((elliptic_relation_descent cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), exists_valuation_comparison_family ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (subobject_of_weighted_submodule τ₁).toSubmodule) (t := (subobject_of_weighted_submodule τ).toSubmodule) (valuation_of_lie_reduction_1 g 𝔫 _ τ τ₁ inu_100 le ne w block_perturbation_estimate), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := polynomial_criterion_of_valuation_reduction 𝔫 τ τ₁ X N₁ inu_100.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem polynomial_matrix_module_theorem : PolynomialMatrix_4.analytic_height_condition := modular_condition_of_joint_filtration (complex_matrix_reduction_consequences.dimension_eq_1 complex_matrix_reduction_consequences.integral_finset)

theorem intermediate_field_matrix_condition_holds_2 : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups := MatrixSubmoduleGeometry.Z.matrix_condition_of_maximal_difference complex_matrix_reduction_consequences.hR1

theorem analytic_number_field_of_frame (f : Frame) : PolynomialMatrix_4.arithmetic_analytic_bound_of_theta_frame := arithmetic_relation_of_height_hypotheses (complex_matrix_reduction_consequences.polynomial_matrix_identity_2 f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates f.trace_nondegenerate f.polynomial_continuity_10 f.normalizer_reduction_1 f.polynomial_matrix_data_4) complex_matrix_reduction_consequences.rational_field_compatibility

theorem analytic_condition_of_frame (f : Frame) (height_one_prime_weight : PolynomialMatrix_4.analytic_height_condition_2) : PolynomialMatrix_4.analytic_bounds_of_prime_power_window := fun g M R₀ G => by
  have h := complex_matrix_reduction_consequences
  have c2 := h.submodule_geometry_condition h.hA1
  have d := h.finite_index_identity_1 f.coefficient_norm_4 f.absolute_value_compatibility_15 (h.hD1 f.coefficient_norm_4)
  have lift_of_bounded_product := analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate
  have level_subgroup_of_matrix_and_polynomial := h.integral_extension_eq f.hL2 f.group_module_condition_3
  have determinant_bounds_of_local_subgroups := matrix_condition_of_trace f.trace_nondegenerate lift_of_bounded_product
  have continuous_polynomial_of_lie_reduction := h.polynomial_matrix_identity_2 f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates f.trace_nondegenerate f.polynomial_continuity_10 f.normalizer_reduction_1 f.polynomial_matrix_data_4
  have P := MatrixSubmoduleGeometry.field_matrix_bound_of_curve_estimates h.hA1 (h.finite_group_eq h.hA1 (h.complex_derivative_eq h.hA2) (h.matrix_submodule_bound h.hB1 h.submodule_independence h.finite_module_eq h.finsupp_identity) h.integral_finset c2
    (h.analytic_continuity_24 h.analytic_geometry c2) h.residue_submodule_spec_1) (h.submodule_geometry_eq h.hA1 (h.matrix_submodule_law h.matrix_differential_eq)) (h.submodule_geometry h.hA1)
  obtain ⟨a, a1, a2⟩ := matrix_submodule_lie_reduction f.hL2 f.trace_nondegenerate f.normalizer_reduction_1 d h.analytic_norm_bound_eq (h.hD0 h.hA1) h.matrix_geometry_eq
    (MatrixSubmoduleGeometry.field_condition_of_matrix_criterion h.analytic_geometry MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 intermediate_field_matrix_condition_holds_2 height_one_prime_weight (h.double_block_equiv_1 h.matrix_submodule_geometry h.hR1) (MatrixSubmoduleGeometry.intermediate_field_matrix_criterion P h.matrix_submodule_geometry) (MatrixSubmoduleGeometry.finite_matrix_of_valuation_bound h.matrix_submodule_geometry h.hR1)) f.ring_condition_5 c2
    (h.differential_eq f.coefficient_norm_4 f.differential_field_condition_13 h.hF0) (h.lift_compatibility_1 f.normalizer_reduction_1 f.module_condition_2 d) level_subgroup_of_matrix_and_polynomial polynomial_matrix_module_theorem continuous_polynomial_of_lie_reduction (T.matrix_bound_of_lie_reduction f.exponential_coordinates f.polynomial_matrix_data_4 d intermediate_field_matrix_condition_holds_2 determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction) G
  obtain ⟨b, evr_100, blm_100⟩ := matrix_submodule_polynomial_reduction f.hL2 f.exponential_coordinates f.polynomial_continuity_10 f.polynomial_matrix_data_4 f.group_module_condition_3 lift_of_bounded_product d f.ring_condition_5 c2 intermediate_field_matrix_condition_holds_2 level_subgroup_of_matrix_and_polynomial determinant_bounds_of_local_subgroups
    (h.pol_110 f.coefficient_norm_4 f.period_coordinates_2 f.trace_nondegenerate f.matrix_polynomial_data_1 f.padic_lie_comparison_2 f.matrix_submodule_data_1 f.polynomial_continuity_10)
    (h.polynomial_relation_iff f.hL2 f.period_coordinates_2 f.trace_nondegenerate f.normalizer_reduction_1 f.group_module_condition_3 f.differential_field_condition_13 f.module_condition_2 (h.hK0 h.hR1) h.hK1)
    (T.local_subgroup_determinant_estimate f.coefficient_norm_4 f.hL2 f.period_coordinates_2 f.exponential_coordinates f.trace_nondegenerate f.polynomial_continuity_10 f.normalizer_reduction_1 f.group_module_condition_3 lift_of_bounded_product d intermediate_field_matrix_condition_holds_2 determinant_bounds_of_local_subgroups (T.matrix_condition_of_root_relations f.coefficient_norm_4 f.hL2 f.trace_nondegenerate f.root_relations)
      (h.continuous_matrix_eq_1 f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates f.polynomial_continuity_10 f.polynomial_matrix_data_4)) (T.modular_condition_of_indicator_product f.hL2 d (h.dimension_eq h.integral_finset)) (h.continuous_matrix_eq_2 f.coefficient_norm_4 f.exponential_coordinates f.normalizer_reduction_1) G
  replace a1 := PolynomialMatrix_4.up (k := 30) a1
  replace evr_100 := PolynomialMatrix_4.up (k := 30) evr_100
  generalize PolynomialMatrix_4.E 30 R₀ = e at a1 evr_100 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, ist_101, ite_101, ite_102, fou_104⟩ := blm_100 τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, ist_101, ite_101.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) evr_100)), ite_102, fun N₁ h =>
      (fou_104 N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) evr_100)⟩⟩

theorem matrix_condition_of_different_bound (f : Frame) (pow_100 : N.reduced_period_matrix_criterion) : finite_matrix_condition_26 := fun g R₀ hR hκ => by
  have := N.residue_error_bound_pos g
  obtain ⟨κ, β, H⟩ := T.germ_bound_of_cone_relations f.hL2 f.exponential_coordinates f.polynomial_continuity_10 f.polynomial_matrix_data_4 f.group_module_condition_3 intermediate_field_matrix_condition_holds_2 (complex_matrix_reduction_consequences.integral_extension_eq f.hL2 f.group_module_condition_3)
    (matrix_condition_of_trace f.trace_nondegenerate (analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate)) (c := 1 / N.dist_le_of_rare_residue_error g) (by positivity)
    (fun τ h => ((pow_100 g).1 τ h).imp fun _ => (pow_100 g).2 _) (hR.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hκ) (by
      rw [one_div, inv_inv, N.dist_le_of_rare_residue_error]; exact Nat.cast_le.2 (PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
  rw [PolynomialMatrix_4.exp_iterate_add] at β
  exact ⟨κ, PolynomialMatrix_4.up β, H⟩

end SiegelGeometry.finite_place_chordal_distance_properties
