import P.ExistsNonzeroTwistedPowerSum_M53720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z.PadicComplexValuation
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.PadicComplexValuation Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.Z.Ari_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
variable {s : ℕ} {w : BoundedProjectionData s} {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma polynomial_bound_by_sixth_power (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma pow_le_pow_of_exponent_bound (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma power_growth_estimate_of_le_pow (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma eight_mul_sq_le_add_three_cube (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma mixed_sum_le_cube (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma triple_mul_le_cube (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma isa_101 (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (eventually_cubic_difference_relation h).trans_eq (iterate_bound_succ j R).symm
lemma EtaleSolution {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((monotone_bound j l).trans_eq (scale_add j k R))
lemma le_iterate_succ_of_le_cube {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := le_iterate_succ_of_growth g ((eventually_cubic_difference_relation h).trans (stage_bound_mono_1 (by omega) _))
end
attribute [local irreducible] A
lemma exists_exponential_counting_parameters {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (monotone_bound 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := isa_101 (pow_le_pow_of_exponent_bound (hs.trans (le_expanded_bound_of_level_le 1 R)) a1 (hn.trans (le_expanded_bound_of_level_le 1 R)))
  have le_one_sub_inv_mul : m ≤ A 3 R := EtaleSolution hm (le_self_add.trans a2)
  have iterate_two_pow_le_ack : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := eventually_cubic_difference_relation (power_growth_estimate_of_le_pow hk hτ he)
  have iterate_ack_le_higher_ack : A 1 R ≤ A 4 R := stage_bound_mono_1 (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((isa_101 (polynomial_bound_by_sixth_power (le_expanded_bound_of_level_le 4 R) (a1.trans iterate_ack_le_higher_ack) (EtaleSolution h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans iterate_two_pow_le_ack).trans iterate_ack_le_higher_ack))).trans (graded_bound_le_iterate g (by omega) R)))
  refine ⟨(g.mono (le_iterate_succ_of_le_cube g (pow_le_pow_of_exponent_bound (map_mul_eq_trace_mul g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (map_mul_eq_trace_mul g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (le_expanded_bound_of_level_le j _)
  have blm_100 : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    isa_101 (triple_mul_le_cube (Nat.add_le_add (le_add_self.trans (le_expanded_bound_of_level_le 1 _)) (by omega)) (y 1) (exists_uniform_valuation_bound_of_is_algebraic (by omega) (by omega)))
  have par_102 : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (isa_101 (triple_mul_le_cube (by omega) (y 3)
    ((exists_uniform_valuation_bound_of_is_algebraic (blm_100.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (iterate_bound_succ 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((graded_bound_le_iterate g h _).trans (map_mul_eq_trace_mul (j := 1) g (by omega) _))
  exact (le_iterate_succ_of_le_cube g (mixed_sum_le_cube (up (by omega) (le_one_sub_inv_mul.trans (monotone_bound 3 le_self_add))) (up (by omega) (iterate_two_pow_le_ack.trans (monotone_bound 1 le_self_add)))
    (up (by omega) (hj.trans (isa_101 (eight_mul_sq_le_add_three_cube par_102)))) (up (by omega) (a1.trans (monotone_bound 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (map_mul_eq_trace_mul g (by omega) _)

theorem plane_curve_parametrization_sum (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : smooth_continuity_condition_2) (weighted_norm_sq_invariant : number_field_valuation_bound) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (analytic_finite_bound_of_metric : automorphy_relation_extension) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) : absolute_value_of_comparison_and_extension := by
  intro pow wn exists_bounded_analytic_order tb tendsto_diagonal_of_uniform D C c F R transfer_invariant_valuation_predicate reduction_lifts_iff_dvd_sub p₁ hp₁ c₁ s X I n₁ exists_minor_with_bounded_coordinates_1 h_arg_2200
  obtain ⟨-, sz, k, h_le_427, exists_valuation_comparison_family⟩ := reduction_lifts_iff_dvd_sub.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → GaloisRigidEquations (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ}, Sig_100 M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ∧ AffineLieMorphism c z 𝒜 c₀ β (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ∧
        monodromy_comparison_condition c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L exists_preimage_of_mem_degree_zero => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((optional_basis_element L C).model.ne p hp)
    have b : GaloisRigidEquations (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [GaloisRigidEquations, show (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (right_frame_restriction exists_preimage_of_mem_degree_zero c₁ p)]
      exact ⟨bas.1, fun j => ((norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := finite_scale_index.Z.A.valuation_bound_of_derivation_stability s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ constraint_entry_diag pair_eq_code_of_equality
    obtain ⟨e, z, l, r⟩ := filtered_rational_section_of_twist (c := c) uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul L exists_preimage_of_mem_degree_zero hp p0 h (v.self_of_nhds constraint_entry_diag).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := reduction_lifts_iff_dvd_sub.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, exists_integral_commutator_expansion⟩ := ex hp₁ n₁ h_arg_2200 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have finite_type_countable_fibre_relations : z (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := exists_integral_commutator_expansion.2.1 ▸ v1
  obtain ⟨U, exists_spanning_field_generators, h_arg_7510, exi_145⟩ := analytic_finite_bound_of_metric D 3 _ _ _ three_pos dvd_rfl (def_100 C) c s _ I z c₁ p₁ hp₁ h_arg_2200 exists_integral_commutator_expansion.1 exists_integral_commutator_expansion.2.1 n₁ exists_integral_commutator_expansion.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ exists_spanning_field_generators
  have good : ∀ᶠ w in 𝓝 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.analytic_sequence_of_auxiliary_hypotheses U p₁) ∧
      FilteredRationalSection (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₁) I (fun w => exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    exists_integral_commutator_expansion.1.eventually_analyticAt.and ((exists_integral_commutator_expansion.1.continuousAt.eventually (c.op.1.mem_nhds finite_type_countable_fibre_relations)).and (h_arg_7510.eventually_nhds.and (exists_integral_commutator_expansion.2.2.ev.and
      (((analytic_at_chart_comp dyadic_quadratic_valuation_bound ((def_100 C).integral_of_derivation_valuation_bounds c₁) exists_integral_commutator_expansion.1 finite_type_countable_fibre_relations).continuousAt.eventually_ne (by simpa only [exists_integral_commutator_expansion.2.1, v2] using n₁)).and
        (((c.ana_103.1 _ finite_type_countable_fibre_relations).continuousAt.comp exists_integral_commutator_expansion.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, exists_integral_commutator_expansion.2.1, v2] using exists_minor_with_bounded_coordinates_1.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, wei_121⟩, inv_height_bound_iff_mul_mem⟩ := ((wn s c.N ρ (fun a w => D.automorphy_factor_pow_ne_zero_and_continuous (g a) (c.pt (z w))) z _
    (fun a => analytic_at_chart_comp dyadic_quadratic_valuation_bound (analytic_on_complex_ball.P.automorphy_factor_mem cn _) exists_integral_commutator_expansion.1 finite_type_countable_fibre_relations) exists_integral_commutator_expansion.1 (injective_fderiv_frame_comp dyadic_quadratic_valuation_bound (def_100 C) hp₁ n₁ exists_integral_commutator_expansion) fun b h => ind b (exi_145 ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨norm_sub_real_le_one_add_im, finite_type_countable_fibre_relations, h_arg_7510, sc, p1, log_product_ratio_le_matrix_bound⟩, wei_121⟩, differential_subsystem_condition⟩ := den h_arg_2200.1 (inv_height_bound_iff_mul_mem.and ((analytic_at_auxiliary_polynomial analyticAt_const
    (analytic_at_complementary_minor (g := g) (P := P) (σ := σ) dyadic_quadratic_valuation_bound cn inv_height_bound_iff_mul_mem.self_of_nhds.1 inv_height_bound_iff_mul_mem.self_of_nhds.2.1)).continuousAt.eventually_ne wei_121))
  obtain ⟨p, f670928⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨mixed_anticommutator_eq_scaled_delta, weighted_idempotent_presentation⟩ := sc.2.self_of_nhds
  have hp := pt_mem_of_mem_chart finite_type_countable_fibre_relations
  have mixed_monomial_reconstruction := (c.bij.1 _ finite_type_countable_fibre_relations).2.symm
  have ad_mul_vec_decomposition := h_arg_7510.self_of_nhds
  beta_reduce at mixed_anticommutator_eq_scaled_delta weighted_idempotent_presentation
  rw [f670928] at mixed_anticommutator_eq_scaled_delta weighted_idempotent_presentation hp mixed_monomial_reconstruction ad_mul_vec_decomposition p1 log_product_ratio_le_matrix_bound
  subst weighted_idempotent_presentation
  obtain ⟨y2, bas⟩ := gen h_arg_2200 mixed_anticommutator_eq_scaled_delta differential_subsystem_condition
  have re := subspace_comparison_of_norm_scaling mixed_anticommutator_eq_scaled_delta y2
  have exists_integral_commutator_expansion : monodromy_comparison_condition c (C.θ 3) c₁ p I z := ⟨norm_sub_real_le_one_add_im, mixed_monomial_reconstruction, by rw [FilteredRationalSection, upper_half_plane_quadruple, re]; exact sc⟩
  have hlo_145 : D.analytic_sequence_of_auxiliary_hypotheses U p₁ = D.analytic_sequence_of_auxiliary_hypotheses U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h ad_mul_vec_decomposition.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h ad_mul_vec_decomposition.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p ad_mul_vec_decomposition s ρ ρ' σ P
  rw [hlo_145] at tb h_arg_7510
  obtain ⟨T, hT, t0⟩ := (def_100 C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨e, he, u₀, exists_injective_matrix_extension, hs, hu⟩ := reduction_lifts_iff_dvd_sub.mul
  obtain ⟨m, hm, exists_bounded_analytic_order⟩ := exists_bounded_analytic_order s ρ
  obtain ⟨q, e', C', q0, hq, tendsto_diagonal_of_uniform⟩ := tendsto_diagonal_of_uniform D C c F R transfer_invariant_valuation_predicate reduction_lifts_iff_dvd_sub _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := analytic_growth_bound_of_local_estimates (c₁ := c₁) dyadic_quadratic_valuation_bound cn (def_100 C) hp hT exists_bounded_analytic_order tb tendsto_diagonal_of_uniform
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := exists_exponential_counting_parameters (X := X) transfer_invariant_valuation_predicate (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp differential_subsystem_condition.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    h_le_427 he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := exists_uniform_theta_exponent cn weighted_norm_sq_invariant exists_valuation_comparison_family exists_injective_matrix_extension hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J power_growth_estimate_of_le_pow
  obtain ⟨M, a, 𝒜, BranchedFiberData, local_orbit_comparison⟩ := reduction_lifts_iff_dvd_sub.fin q q0
  obtain ⟨L, exists_preimage_of_mem_degree_zero⟩ := BranchedFiberData.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L exists_preimage_of_mem_degree_zero
  have f1 := assemble_coefficient_data_congr (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have sta_101 := fun z' (b : monodromy_comparison_condition c (C.θ 3) c₁ p I z') γ => homogeneous_term_weight_congr (W := D.analytic_sequence_of_auxiliary_hypotheses U p) f1
    ((monodromy_comparison_of_two_charts finite_scale_index.Z.A.valuation_bound_of_derivation_stability uniform_points_of_dehomogenization_2 (def_100 C) hp p1 bas exists_integral_commutator_expansion b).fun_comp fun v => c.cd (arithmeticAction_1 γ (c.pt v)))
  have dependent_pair_germ_bound : ∀ z', monodromy_comparison_condition c (C.θ 3) c₁ p I z' → c.pt (z' (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, sum_100 D y ^ e * ‖(D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D δ) y)⁻¹ ^ (2 * e)‖ = sum_100 D (arithmeticAction_1 δ y) ^ e := fun δ d y o => by
    obtain ⟨eventually_eq_of_equal_invariants, -, derivation_coordinate_eq_sum⟩ := analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (Moc_103.algebraic_adjoin_of_dimension_gap d) o
    rw [← derivation_coordinate_eq_sum, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 eventually_eq_of_equal_invariants), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.norm_kronecker_eq_mul M => (⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩ : D.norm_kronecker_eq_mul 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have symmetric_shear_conjugation := fun γ : D.norm_kronecker_eq_mul M => pow_pos (gp _ (rescaled_vector_mem γ.2 hp)).1 e
  have s1 := (exists_injective_matrix_extension.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (symmetric_shear_conjugation γ).le) (fun γ => hu p hp ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩) s1.summable
  obtain ⟨x, x1, analytic_bound_of_sum⟩ := projection_growth_estimate h ρ
  obtain ⟨δ, j, hj, nz⟩ := exists_nonzero_twisted_power_sum pow (a := fun γ : D.norm_kronecker_eq_mul M => homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) (assemble_coefficient_data (C.θ 3) g P σ T c₁ n) (mul_vec_affine_eq c γ z) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D δ⁻¹.1) (arithmeticAction_1 γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) symmetric_shear_conjugation (fun γ => by
      have := signed_level_set_estimate K J.1 L exists_preimage_of_mem_degree_zero local_orbit_comparison l (A := exists_uniformization_lattice s) analyticAt_const x1 (fun j _ => analytic_bound_of_sum.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ _ _ = _ from congrFun (right_frame_restriction exists_preimage_of_mem_degree_zero c₁ _) c₁, dependent_pair_germ_bound z' b, exists_intermediate_field_with_indep_generators, div_self p1,
        show of (exists_uniformization_lattice s _) = 1 from Matrix.ext fun a b => by simp [exists_uniformization_lattice, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, indexed_matrix_action cn (def_100 C) exists_valuation_comparison_family (generated_le_of_subset (prime_power_modulus_comparison L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (sta_101 z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [homogeneous_term_weight_congr (z := mul_vec_affine_eq c (1 : D.norm_kronecker_eq_mul M) z) (z' := z) f1 ((norm_sub_real_le_one_add_im.continuousAt.eventually (c.op.1.mem_nhds finite_type_countable_fibre_relations)).mono fun w h =>
        (congrArg c.cd (analytic_on_complex_ball.P.one_matrix_action _)).trans (c.bij.1 _ h).2), homogeneous_term_weight, if_pos h_arg_7510, assemble_coefficient_data, f670928]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n wei_121))
    (fun δ γ => (mu _ δ⁻¹.2 _ (rescaled_vector_mem γ.2 hp)).trans (by rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.norm_kronecker_eq_mul M => hu p hp ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj exists_injective_matrix_extension u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have curve_point_vanishing_of_fiber_hypotheses := (gp p hp).1.le
      have integer_ring_criterion_of_saturation : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * sum_100 D p) := mul_le_mul c2 ((reduction_lifts_iff_dvd_sub.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have curve_point_bound_of_auxiliary_bounds := (pow_le_pow_right₀ (analytic_on_complex_ball.P.one_le_log_norm_discr_sum p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans integer_ring_criterion_of_saturation) R)
      rw [← mul_assoc, mul_pow] at curve_point_bound_of_auxiliary_bounds
      have valuation_extension_of_approximation := curve_point_bound_of_auxiliary_bounds.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one curve_point_vanishing_of_fiber_hypotheses (gp p hp).2.1 he) (by positivity))
      rw [show arithmeticAction_1 (1 : D.norm_kronecker_eq_mul M).1 p = p from analytic_on_complex_ball.P.one_matrix_action p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right valuation_extension_of_approximation (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', evr_100⟩ := translated_series_bound J ⟨_, generated_le_of_subset (prime_power_modulus_comparison L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, BranchedFiberData.mono n1, p0, analytic_germ_comparison_1 (weighted_section_norm_bound K (ν := fun y => (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (arithmeticAction_1 δ⁻¹.1 y) * sum_100 D (arithmeticAction_1 δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, evr_100 y o⟩) j) J' L exists_preimage_of_mem_degree_zero local_orbit_comparison p1 (power_growth_estimate_of_le_pow _ hj) uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((analytic_at_assemble_coefficient_data dyadic_quadratic_valuation_bound cn (def_100 C) n z w a o).mul (((analytic_at_chart_comp dyadic_quadratic_valuation_bound (analytic_on_complex_ball.P.automorphy_factor_mem cn _) a o).inv
      (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (Moc_103.algebraic_adjoin_of_dimension_gap δ⁻¹.2) (pt_mem_of_mem_chart o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.norm_kronecker_eq_mul M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, indexed_matrix_action cn (def_100 C) exists_valuation_comparison_family (generated_le_of_subset (prime_power_modulus_comparison L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (sta_101 z' b' γ))
    change homogeneous_term_weight _ _ _ (mul_vec_affine_eq c γ z') _ = (homogeneous_term_weight _ _ _ (mul_vec_affine_eq c γ z') _ * _) ^ _
    unfold homogeneous_term_weight
    split_ifs
    · beta_reduce
      rw [(affine_action_mem_and_point_eq γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, dependent_pair_germ_bound z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end PolynomialMethods.Z.PadicComplexValuation
