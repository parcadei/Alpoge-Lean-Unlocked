import P.PolynomialExpressionBoundMapOfMonomial_M14352

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is SurjectiveParabolicLieEndomorphism)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : complex_coordinate_condition D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
section
include A
theorem mem_relation_of_specializations (n : W.ζ 1 i = 0) (h : b ∈ W.action_mem_iff (W.Z V.toSubring i)) : b ∈ extended_lie_algebra.algebraic_relation_of_cofinite_specializations W.F V.toSubring := by
  have : IsAlgClosed Alg_100 := IsAlgClosure.isAlgClosed ℚ
  replace h := valuation_space_mono (generated_space_le_of_mem le_rfl fun l => by rw [LocalEvaluationField.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Alg_100) (K := integralClosure Alg_100 W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure Alg_100 W.F) b (is_integral_of_subalgebra_inclusion (S' := (integralClosure Alg_100 W.F).toSubring) (weighted_sum_bound_1 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact extended_lie_algebra.derivation_variable_mem_supported ((A.eval_rational_period_map k c).int (S := extended_lie_algebra.algebraic_relation_of_cofinite_specializations _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.eval_rational_period_map k c'⟩) h)
theorem theta_ne_zero_of_zeta_ne_zero (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.integral_matrix_of_theta_ratio k z i).eval_ne_zero_iff_eventually (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [LocalEvaluationField.f, inv_div]; exact h l))).1
variable (t : LocalModelCompatibility o m ε W ψ) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization)
include t polynomial_bound_of_canonical_heights
theorem zeta_ratio_mem {d} (h : ∀ g, WeightedPullbackData D D d (o.mat g) → m.OrderedFamilyIso V m g) (α) (k : WeightedPullbackData D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.action_mem_iff (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (polynomial_bound_of_canonical_heights D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [action_inv_apply]; exact m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart _ _)),
    ideal_tuple_condition_action (m.map_zeta_ratio_inv_action (ε.symm r)), by rw [pow_one]; exact valuation_eval_degree_bound t n g r⟩
theorem isi_100 (g_of_lefschetz_and_symmetric_operators : IntegralValuations.PairedRepresentationBounds m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := extended_lie_algebra.algebraic_relation_of_cofinite_specializations _ _) (mem_relation_of_specializations A n h.2)
  have d := polynomial_bound_of_canonical_heights D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ exists_ne_zero_and_nat_for_all_valuations t.is.1.norm_kronecker_eq_mul).1 h
  obtain ⟨-, _, _, _, -, g⟩ := g_of_lefschetz_and_symmetric_operators
  exact d.1.2 ⟨j, f, g.exi_104 (m.sum_smul_div_pow_mem.1 a).1 (m.sum_smul_div_pow_mem.1 a).2, e⟩
theorem successor_submodule_condition (integral_field_realization_norm_of_coords : IntegralValuations.weighted_residue_transform) (g_of_lefschetz_and_symmetric_operators : IntegralValuations.PairedRepresentationBounds m V p) {σ u Φ Ψ} (lv : ThresholdIndexedPath M) (L : admissible_weight.Sig_100 (D' := D) o 1 M B) (q : m.Ari_100 B) (unit_equation_ratio_height_le : σ (C.ζ 3) = C.ζ 3)
    (mk : C.GaloisLevelCompatibility σ y y' u) (cg : ConjugatePeriodLattice (3 * M) (u (3 * M)) 1) (automorphism_compatible_of_map_constants : T.compatible_automorphisms σ Φ) (mv : ∀ x x' w, C.GaloisLevelCompatibility σ (admissible_weight.field_range_le_of_ratios_generate o 1 x) (admissible_weight.field_range_le_of_ratios_generate o 1 x') w →
      ConjugatePeriodLattice (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.orbit_approximation σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.ValuationIntegralityCriterion V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.WittCoordinateLift V x) (act : W.AdmissibleSubobjectAction σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := mem_relation_of_specializations A n hb.2
    have hf := m.top_bound_le_subgroup_bound q.le (m.derivation_variable_mem_supported a)
    obtain ⟨k, g, hg, e, -⟩ := exists_power_division_with_ideal_bounds integral_field_realization_norm_of_coords g_of_lefschetz_and_symmetric_operators (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.integral_piece_le_bounded_piece lv.2 (le_sup_left (a := extended_lie_algebra.algebraic_relation_of_cofinite_specializations _ _) ⟨(sq_le_sum_norm_pow_sq σ c - c) ^ k / p, ?_, by
      rw [act.cs c (sq_le_sum_norm_pow_sq σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, automorphism_compatible_of_map_constants.1, AlgHom.commutes] at e
    change algebraMap Alg_100 ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap Alg_100 ℂ (sq_le_sum_norm_pow_sq σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 g_of_lefschetz_and_symmetric_operators.1.ne_zero)]
    exact m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 pt.1) (m.sum_smul_div_pow_mem.1 hg).2
  have bounded_polynomial_projection := fun b => (polynomial_bound_of_canonical_heights D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (bounded_polynomial_projection b).1 hb
  have d' := automorphism_compatible_of_map_constants.2.1 j f d
  obtain ⟨b', e'⟩ := exists_lift_mul_coordinate_pow ψ ((exists_nonzero_projective_rank t).1 n) d'
  have polynomial_model_element : ThresholdIndexedPath (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have exists_alg_equiv_of_fixed_values := (act.lv _ polynomial_model_element b').2 ((act.lv _ polynomial_model_element b').1.1 (arithmetic_family_mono_dvd (dvd_mul_left _ _) ((bounded_polynomial_projection _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := theta_ne_zero_of_zeta_ne_zero A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.pow_mul_mem_of_span_mul_le
    obtain ⟨y', w, mk', bounded_weighted_family_estimate⟩ := exists_compatible_conjugate_point mk polynomial_model_element.1 polynomial_model_element.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := polynomial_expression_bound_map_of_monomials t x₁
    obtain ⟨c₂, n₂, h₂⟩ := polynomial_expression_bound_map_of_monomials t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [eval_chart_coordinate, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (eval_ne_zero_iff_theta_ne_zero t x₁).2 k
    have := eval_polynomial_substitution t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [exists_normalized_scalar, exists_normalized_scalar, projection_smul_2]) (conjugate_period_lattice_trans bounded_weighted_family_estimate cg) hz f (m.sum_smul_div_pow_mem.1 hf).1, hz, projection_smul_2, ← map_pow, ← map_div₀,
      (eval_polynomial_substitution t d e k).lift_unique_of_jacobian a] at this
    exact this.lift_unique_of_jacobian (exists_alg_equiv_of_fixed_values _ _ _ _ mk' bounded_weighted_family_estimate a')
  obtain ⟨k, g, hg, r, dg⟩ := exists_power_division_with_ideal_bounds integral_field_realization_norm_of_coords g_of_lefschetz_and_symmetric_operators (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (bounded_polynomial_projection _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 g_of_lefschetz_and_symmetric_operators.1.ne_zero)]
end

theorem admissible_weight_valuation_bound_1 (admissible_weight_of_valuation : admissible_weight.polynomial_valuation_condition_12) (inertia_action_of_finite_order : admissible_weight.valuative_polynomial_condition) (star : admissible_weight.binary_polynomial_valuation_condition) (exists_integral_commutator_expansion : admissible_weight.polynomial_valuation_principle_2) (transform_polynomial_pair : admissible_weight.kernel_vector_polynomial_valuation_condition_1) (integral_field_realization_norm_of_coords : IntegralValuations.weighted_residue_transform) (valuation_bound_of_integrality : ValuationLinearAlgebra.mv_polynomial_valuation_criterion) (sub_one_annihilates_and_commutes_ad : ValuationLinearAlgebra.parametrization_local_field_condition)
    (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix) (off : valued_field_generation_condition) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (a1 : uniform_lie_comparison) (a2 : binary_lie_comparison_property) (a3 : root_pairing_trichotomy_2) (iterate_two_pow_le_ack : differential_independence_3) (analytic_integral_condition_holds : integer_exponent_data.analytic_integral_condition_1) (S : DerivationEmbeddingInvariance) (all : even_theta_integrality S) : assemble_coefficient_data S := by
  intro D 𝔱 T o m x exi_138 is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, g_of_lefschetz_and_symmetric_operators⟩ := admissible_weight_of_valuation T m o.can.1
  obtain ⟨N₂, power_growth_estimate_of_le_pow, valuation_specialization_of_integral_generator⟩ := valuation_bound_of_integrality D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, polynomial_bound_by_sixth_power, al⟩ := all D D
  obtain ⟨N₄, eight_mul_sq_le_add_three_cube, up⟩ := small_range_observable m x
  obtain ⟨K₂, h_arg_3545, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, h_arg_1340, trace_mul_nilpotent_eq_zero⟩ := sub_one_annihilates_and_commutes_ad D (S.C D) _ 3 (partial_derivative_relations D _ 𝔱 exi_138).1 three_pos dvd_rfl
  obtain ⟨ζ, az, transform_polynomial_pair⟩ := transform_polynomial_pair T D D o 1 _ m ⟨1, orbit_approximation_even_scale⟩ is
  obtain ⟨padic_subfield, h_arg_11549, four_tuple_coordinates, delta_le_initial_mul_pow_two⟩ : ∃ padic_subfield : BoundedLieFiltration, FiniteDimensional ℚ padic_subfield ∧ ζ ∈ padic_subfield ∧ m.cartier_image_condition padic_subfield x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, exists_monic_division_degree_bound, le, t, un, iterate_two_pow_le_ack⟩ := iterate_two_pow_le_ack T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ padic_subfield))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight⟩ := iterate_two_pow_le_ack id
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2, le_add_left_1, bracket_mem_second_step, transcendence_basis_specialization_step⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.LocalArithmeticCompatibility H N₀ := ⟨f1, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2, le_add_left_1, bracket_mem_second_step, h1, h3, f2, map_ring_bifiltration_exp_mul_exp, h2, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight⟩
  clear f1 f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine bracket_eq_zero_of_fixed bracket_map_of_fixed_vector trace_matrix_mul_vec_eq_zero measure_bound_at_eight g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups continuous_polynomial_of_lie_reduction matrix_bound_of_auxiliary_estimates local_valuation_bound_holds_2 le_add_left_1 bracket_mem_second_step h1 h2 h3 iterate_two_pow_le_ack
  have b := exists_integral_commutator_expansion T D D o 1 _ m ⟨1, orbit_approximation_even_scale⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans exists_monic_division_degree_bound) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have exi_119 : ∀ d, 0 < d → ThresholdIndexedPath (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans exists_monic_division_degree_bound, le.1.1, A, fun p hp n v d hd => ?_, transcendence_basis_specialization_step, fun p hp n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (exi_119 d hd.1).1 (exi_119 d hd.1).2
    exact ⟨a3 _ _ B (exi_119 d hd.1) (valuation_eq_one_of_not_dvd_1 hp v.lt n) L (inertia_action_of_finite_order T m _ p (g_of_lefschetz_and_symmetric_operators p hp p1 _ v.lt) B q (u p hp ⟨(exi_119 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      zeta_ratio_mem A t polynomial_bound_of_canonical_heights fun g k => (valuation_specialization_of_integral_generator p hp p2 _ v.lt v.lt (al p hp projection_eq_of_bracket_eq_zero v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have closed_pair_orbit_bound : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have curve_point_vanishing_of_fiber_hypotheses := (hp.coprime_iff_not_dvd.2 closed_pair_orbit_bound).symm
  have exists_unique_adic_variable_lift : ∀ (M : ℕ) B, M.Coprime p → admissible_weight.Sig_100 (D' := D) o 1 M B → m.Ari_100 B → m.SplitInvariantFrame v.V B := fun M B c L q =>
    exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.exists_unique_adic_variable_lift M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, ThresholdIndexedPath M → M.Coprime p → W.SplitInvariantFrame v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_eq_one_of_not_dvd_1 hp v.lt n) L (exists_unique_adic_variable_lift M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (exists_integer_of_frobenius_congruent hp v.lt k (exists_uniform_exponent_for_matrix_coefficients.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim closed_pair_orbit_bound n, exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1, pr⟩, et', fun d c => ⟨et' _ (exi_119 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (curve_point_vanishing_of_fiber_hypotheses.mul_left (c.pow_left 2)), zeta_ratio_mem A t polynomial_bound_of_canonical_heights fun g => exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.iso d g c⟩, isi_100 A t polynomial_bound_of_canonical_heights exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators,
    (al p hp projection_eq_of_bracket_eq_zero v).2.1, norm_correction_le_tenth t exists_integral_commutator_expansion polynomial_bound_of_canonical_heights A v, norm_bound_high_imaginary t exists_integral_commutator_expansion polynomial_bound_of_canonical_heights A analytic_integral_condition_holds exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators (up p hp transpose_mul_form_eq_form_mul _ v.lt) exists_unique_adic_variable_lift, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1, fun b _ => exists_residue_specialization exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.2 b⟩
  have := A.fin.1
  have fx := fixes_field_of_residue_approximation hp.ne_zero exists_uniform_exponent_for_matrix_coefficients.cartier_operator_of_perfect_field.1 pr i
  obtain ⟨unit_equation_ratio_height_le, ⟨u, mk⟩, -⟩ := trace_mul_nilpotent_eq_zero σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.exists_integral_commutator_expansion
  have cg : ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1 := fun M c => ((exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.tower_1 M 0 c).2.1 Alg_100 σ _ u (fun i i' => by
    simpa only [exists_normalized_scalar] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (is_algebraic_of_forall_valuation_subrings t exists_integral_commutator_expansion pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, automorphism_compatible_of_map_constants, finite_of_separating_valuations, co, mv⟩ := transform_polynomial_pair σ _ _ u M B (fx _ (le.2.2 four_tuple_coordinates)) mk lv.1 L q (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => successor_submodule_condition A t polynomial_bound_of_canonical_heights integral_field_realization_norm_of_coords exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators lv L q unit_equation_ratio_height_le mk (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c)) automorphism_compatible_of_map_constants mv (fun f h =>
    (star T m _ p exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators B σ Φ x q (exists_unique_adic_variable_lift M B c L q) automorphism_compatible_of_map_constants (fun a k h => i a h k) finite_of_separating_valuations co pt rat (mv x x u (by rwa [exists_normalized_scalar])
      (cg _ (curve_point_vanishing_of_fiber_hypotheses.mul_left c)) fun k => (fx _ (le.2.2 (delta_le_initial_mul_pow_two k))).symm) f h).imp_right And.left) pt act⟩

end finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
