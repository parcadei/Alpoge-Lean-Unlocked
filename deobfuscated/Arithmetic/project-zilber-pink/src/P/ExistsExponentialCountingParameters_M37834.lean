import P.ContDiffAndPolynomialOfLinearGenerator_M74158
import P.ExistsFactorialUnitThresholdOfStd_M38972
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex Asymptotics finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (valuation_neighborhood_condition polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le sum_sq_norm_inner_matrix_mul_vec_eq)
open W (Le bounded_complex_family aeval_eq_zero_iff_of_prime_relation)
open E (Equ_100)
open finite_scale_index.fib_100 (conjugate_period_lattice_trans is_symm_congr conjugate_period_lattice_refl conjugate_period_lattice_mul reverse_mul_congruent_one)
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {σ : ℂ ≃+* ℂ} {x y : complex_coordinate_condition D.n ℝ}

theorem sum_abs_log_finite_places_le {k : Equ_100} (h : C.GeneratedFunctionAlgebra k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.GaloisLevelCompatibility σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((def_100 C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((def_100 C).sep x q.2.1 y h.1).1 (homogeneous_elimination_of_weighted_matrix ((eq_zero_of_all_conjugates_killed q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (filtered_expansion_entries q a b))
  have := ((fib_100.local_matrix_mul_vec_mem D (fib_100.graded_matrix_ring C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem exists_level_compatible_map {N u u₀ x'} (p : 0 < N) (h : C.conjugate_orbit_condition σ u N x' x) (m : C.GaloisLevelCompatibility σ x x u₀) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, x' = arithmeticAction_1 γ x ∧ ConjugatePeriodLattice N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := conjugate_period_lattice_mul (reverse_mul_congruent_one (i N p)) (conjugate_period_lattice_refl (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_mul c (q N p))) this⟩
theorem exists_exponential_counting_parameters {ρ m E n w B d s Y : ℝ} {a b : ℕ} (family_projection_1 : 0 < ρ) (inverse_matrix_relations : 0 < E) (n0 : 0 ≤ n) (wei_121 : 0 ≤ w) (constantZero_1 : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (DedekindArithmetic_10 : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have AnalyticPolynomials_1 : 1 ≤ Y := one_le_two.trans DedekindArithmetic_10
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ inverse_matrix_relations] at h
    exact h.trans_eq (by ring)) family_projection_1
  have a1 := one_le_pow₀ (n := a + b) AnalyticPolynomials_1
  have a2 := one_le_pow₀ (n := b) AnalyticPolynomials_1
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right constantZero_1, le_mul_of_one_le_right constantZero_1 a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem analytic_condition_of_even_theta_relations (S : DerivationEmbeddingInvariance) : analytic_prime_condition_3 S := by
  intro pf submodule_estimate_of_analytic_bounds continuous_projection_det coordinate_dependence cls eventually_analytic_orbit_relation h_loc_10353 D cr
  obtain ⟨c, hc⟩ := h_loc_10353 D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv reindex_sigma_of_admissible h_loc_19286 ho hX constantZero_1 st h o exi_138 => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc reindex_sigma_of_admissible h_loc_19286 ho st h o
  obtain ⟨is_compatible_lie_extension, integral_block_form, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (def_100 C).full
  have aeval_mem_span_of_quotient_span : ∀ i, D.OrthogonalTripotentDecomposition N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(def_100 C).integral_of_derivation_valuation_bounds i, fun γ g => (weight_submonoid.P.coordinate_decomposition wt i).2 γ (fib_100.generated_le_of_subset integral_block_form g)⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, exists_alg_equiv_of_fixed_values⟩ := continuous_projection_det D C N k₀ is_compatible_lie_extension integral_block_form wt
  obtain ⟨e, f, e0, exists_valuation_comparison_family, hf⟩ := coordinate_dependence D _ (C.θ 3) N k₀ w n B ψ aeval_mem_span_of_quotient_span h r tendsto_inv_pow_at_top_zero
  obtain ⟨cl, s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := cls D p E N v.hp.1 cp
  have nz := (def_100 C).model.ne
  have mem_span_variables_of_constant_coeff_zero : ∀ g ∈ SubspaceDivisorData D p E N, aeval_eq_zero_iff_of_prime_relation g y ∈ D.X := fun g q => q.1.2 y h_loc_19286.1
  have ac : ∀ (γ : matrix_transformation_group D.n) g, aeval_eq_zero_iff_of_prime_relation (pairing_condition_of_abs_det_le γ.1 * g) y = arithmeticAction_1 γ (aeval_eq_zero_iff_of_prime_relation g y) := fun γ g => (paired_matrix_action_mul (inv_height_bound_iff_mul_mem γ) g y).trans (eval_mul_arithmetic_action γ _)
  obtain ⟨-, j, -, decode_assignment, -⟩ := st 0 0 0 ⟨(analytic_on_complex_ball.P.intertwining_condition D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have inverse_matrix_relations : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le decode_assignment)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have first_variable_not_mem_ideal := ho.1
  have := pf p v k _ _ s (fun g => f (aeval_eq_zero_iff_of_prime_relation g y)) (fun g => C.θ 3 (aeval_eq_zero_iff_of_prime_relation g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) h_loc_19286.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (mem_span_variables_of_constant_coeff_zero g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (exists_exponential_counting_parameters (ρ := r * e) (by positivity) inverse_matrix_relations n.cast_nonneg w.cast_nonneg constantZero_1 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ inverse_matrix_relations.le (by linarith) _))) ?_).not_gt exi_138
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (mem_span_variables_of_constant_coeff_zero g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (fib_100.generated_le_of_subset integral_block_form a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y h_loc_19286.1 X g _ first_variable_not_mem_ideal ⟨nz y h_loc_19286.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.IntegralLinearIndependence.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := sum_abs_log_finite_places_le C h_loc_19286 hσ
  obtain ⟨u₀, h_arg_12807⟩ := sum_abs_log_finite_places_le C reindex_sigma_of_admissible hσ
  have unit_equation_ratio_height_le := hσ _ h_loc_19286.2.2.1
  obtain ⟨f', h_loc_15331, hf'⟩ := exists_alg_equiv_of_fixed_values σ y y u _ _ f unit_equation_ratio_height_le mu exists_valuation_comparison_family fun x q => (hf x q).1
  generalize r * (e * n * w) = K at exists_valuation_comparison_family h_loc_15331 hf hf' ⊢
  obtain ⟨x', bifiltration_and_deriv_compatibility_of_over⟩ := exists_theta_mem_mul_with_smul_identity C is_compatible_lie_extension integral_block_form mu x reindex_sigma_of_admissible.1
  obtain ⟨γ, g, rfl, cg⟩ := exists_level_compatible_map C is_compatible_lie_extension bifiltration_and_deriv_compatibility_of_over h_arg_12807
  obtain ⟨v', h_mem_2556, commuting_span_involution_bound⟩ := bifiltration_and_deriv_compatibility_of_over
  obtain ⟨α, j, a1, a2, a3, le_one_sub_inv_mul, l⟩ := st K _ f' ⟨h_loc_15331.1, fun x q => by
      obtain ⟨x₁, bifiltration_and_deriv_compatibility_of_over⟩ := exists_theta_mem_mul_with_smul_identity C is_compatible_lie_extension integral_block_form mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ bifiltration_and_deriv_compatibility_of_over
      exact abs_entry_le_row_bound v ((congrArg₂ (Le _ K) t2 t1).mpr (le_smul (bound_preserved_by_automorphism (hf _ (C.wf _ _ _ _ bifiltration_and_deriv_compatibility_of_over.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [h_loc_15331.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.Moc_103.quadratic_matrix_transformation aeval_mem_span_of_quotient_span a q))]; rfl⟩
    (submodule_estimate_of_analytic_bounds D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      is_compatible_lie_extension integral_block_form unit_equation_ratio_height_le h_mem_2556 (fun i => by cases i; exacts [⟨exists_valuation_comparison_family, h_loc_15331⟩, ⟨orthogonal_decomposition_pow (aeval_mem_span_of_quotient_span _) K, orthogonal_decomposition_pow (aeval_mem_span_of_quotient_span _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, conjugate_period_lattice_trans b commuting_span_involution_bound⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (rescaled_vector_mem g reindex_sigma_of_admissible.1)).2.2 m fun δ a => by
        rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]
        refine o _ (mul_mem (fib_100.generated_le_of_subset integral_block_form a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, h_arg_12807⟩ (conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl ?_) cg)
        simpa using conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul a) (conjugate_period_lattice_refl (A := γ.1))))
  obtain ⟨g', q, bifiltration_and_deriv_compatibility_of_over⟩ := eventually_analytic_orbit_relation D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, le_one_sub_inv_mul⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := mul_vec_eq_zero_of_det_ne_zero g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ bifiltration_and_deriv_compatibility_of_over
  have n1 := nz _ (mem_span_variables_of_constant_coeff_zero _ q)
  rw [ac, Z.Moc_103.quadratic_matrix_transformation aeval_mem_span_of_quotient_span a (mem_span_variables_of_constant_coeff_zero _ (s2 q₀))] at t1 n1
  rw [ac, exists_valuation_comparison_family.2 δ a _ (mem_span_variables_of_constant_coeff_zero _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end finite_scale_index.idempotent_component_hom.Q
