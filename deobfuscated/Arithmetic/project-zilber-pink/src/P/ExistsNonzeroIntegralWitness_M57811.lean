import P.ExistsCoordinateMinor_M30673

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.weight_submonoid.P
open Matrix Complex MvPolynomial Sym_100.B finite_scale_index.analytic_on_complex_ball finite_scale_index.analytic_on_complex_ball.P finite_scale_index.fib_100.Ab finite_scale_index.H finite_scale_index.N.IntermediateFieldIntegrality_2 SiegelGeometry.scalar_extension_condition_1
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound SL analytic_condition_on_polynomials analytic_mv_polynomial_condition)
open finite_scale_index.fib_100.ContinuousAnalyticMaps_1 (eval_mem_weight_filtration)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul coordinate_delta_identity)
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open PolynomialMethods.NumberFieldPolynomials_5 (polynomial_sum_range_bound up exi_138 algebraic_relation_of_cofinite_specializations iterate_bound_add level_bound_mono exists_uniform_power_bound_1)
open PolynomialMethods.weight_submonoid (exists_polynomial_circuit_coefficients weighted_projectors_mul_inverse det_rename_update_eq_update_row valuation_matrix_aeval add_lt_of_lt_1 exists_ball_eventually_regular auxiliary_quartic_bounds aeval_option_map_of_fixed is_term_eval_section ControlledLocalParameters CyclotomicBaseField BoundedAdicLifting period_lattice)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {c : HomogeneousConePresentation D} {k : ℕ} {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : PointedDifferentialAlgebra A c.N} {τ : intertwining_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : determinant_product_equations c y R τ e B G ν)
  (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : smooth_continuity_condition_2) (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11)
  (wo : holds_after_finite_extension.analytic_regularity_3) (wz : analytic_mv_polynomial_condition) (analytic_comparison_of_trace : analytic_condition_on_polynomials) (sl : SL) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (w : RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k) (g : chart_arithmetic_condition C c k ζ z) (h : D.complex_matrix_function_condition y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exists_rational_intertwiner_of_weight_vanishing C i₀ y ≠ 0) (hI : exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he
variable {t : Fin (C.r 3) → intertwining_condition D} (ht : ∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i) (a : D.OrderedFamilyIso D α) (b : aeval_preserves_congruence D α y = y) (ch : finite_scale_index.N.analytic_matrix_condition_17) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis)
  (mollify_support_and_fderiv : F.differentiability_continuity_condition_3) (pd : PolynomialMethods.weight_submonoid.exists_zero_free_coordinate_polynomials) {valuation_filtration_piece : ℕ} (J₀ : ControlledLocalParameters C c k valuation_filtration_piece ζ z y α)
include ht a b ch h_loc_2298 mollify_support_and_fderiv pd J₀
theorem exists_nonzero_integral_witness : ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses α * B) ∧ ∃ l, l = (G * intermediate_field_of_polynomial_hypotheses α * B).det ^ k ∧ (∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PolynomialMethods.A 2 valuation_filtration_piece ∧ PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 70 valuation_filtration_piece) P ∧
      ∀ t r, PolynomialMethods.ZeroFreePolydisc (PolynomialMethods.A 70 valuation_filtration_piece) (Q t r)) ∧
    (∀ t, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 72 valuation_filtration_piece) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * e721402 R ((fun i => e' * τ (t i)) ∘ I) = e721402 R ((fun i => e' * τ (t i)) ∘ I) * eval_sum_elim_eq_algebra_map_mul 1 0 (G * intermediate_field_of_polynomial_hypotheses α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := exists_orthogonal_decomposition c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_zero_free_polydisc X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b ch h_loc_2298 mollify_support_and_fderiv pd J₀
  generalize G * intermediate_field_of_polynomial_hypotheses α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => transpose_mul_form_eq_form_mul (.inl i) _ (ht i)
  have spe_100 := fun i => transpose_mul_form_eq_form_mul (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have finite_prime_condition_of_max_valuation_diff := fun i => (spe_100 i).trans (e1 i _ rfl)
  have integral_polynomial_hypothesis_of_aux_conditions : R.ev e' * exists_rational_intertwiner_of_weight_vanishing C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have eval_zero_combination_eq_sq : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [finite_prime_condition_of_max_valuation_diff, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, integral_polynomial_hypothesis_of_aux_conditions, smul_eq_mul, mul_one]
  have analytic_at_of_local_condition : T.det ^ k ≠ 0 := by
    rw [← eval_zero_combination_eq_sq, spe_100, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one integral_polynomial_hypothesis_of_aux_conditions) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (automorphy_factor_ne_zero_of_iso cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, eval_zero_combination_eq_sq ▸ p2 _, analytic_at_of_local_condition, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, projection_eq_of_bracket_eq_zero, fun i => ⟨e2 i, finite_prime_condition_of_max_valuation_diff i⟩,
    fun a t => (closed_pair_orbit_bound t).2 a, _, fun r s => ?_, (smul_inv_smul₀ analytic_at_of_local_condition _).symm, ?_⟩
  · exact valuation_matrix_aeval J₀.sd.1.1 (weighted_projectors_mul_inverse (PolynomialMethods.AckermannBounds_1.dependent_inv (eval_zero_combination_eq_sq ▸ p2 _ : PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) _))) (by
      rw [of_apply, map_aeval_int_1]; exact aeval_option_map_of_fixed J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => weighted_projectors_mul_inverse (p2 t))
  rw [smul_mul_assoc, inv_smul_eq_iff₀ analytic_at_of_local_condition, ← frame_change_matrix s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (closed_pair_orbit_bound (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), projection_eq_of_bracket_eq_zero, one_mul, map_sum, e2, finite_prime_condition_of_max_valuation_diff, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((closed_pair_orbit_bound (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), projection_eq_of_bracket_eq_zero, one_mul, map_sum, e2, finite_prime_condition_of_max_valuation_diff, Derivation.map_smul, map_smul] at this
    exact this.symm
variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_mem_1711 : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v → O.valuation μ = γ)
include h_mem_1711 hγ
theorem exists_diagonalization_of_eigenspaces_span (embed_doubled_index : PolynomialMethods.weight_submonoid.prime_ideal_condition_9) (sp : ⨆ μ, Module.End.eigenspace (intermediate_field_of_polynomial_hypotheses α).mulVecLin μ = ⊤) : ∃ (P : transform_compatible c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * intermediate_field_of_polynomial_hypotheses α * (B * P) = diagonal Λ ∧ (∀ a, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 30 (PolynomialMethods.A 72 valuation_filtration_piece)) (Λ a)) ∧
      ∀ i j, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 30 (PolynomialMethods.A 72 valuation_filtration_piece)) (e721402 (eval_eq_zero_of_aeval_eq_zero_of_indep R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, transpose_mul_form_eq_form_mul, -, J, derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value⟩ :=
    exists_nonzero_integral_witness X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b ch h_loc_2298 mollify_support_and_fderiv pd J₀
  obtain ⟨P, Λ, p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := embed_doubled_index _ _ J _ _ (exi_138 J₀.sd.1.1) (polynomial_sum_range_bound (by have := J₀.sd.2.2.2; have := w.1; omega)) derivation_coordinate_eq_sum
    (fun i => by have := weighted_projectors_mul_inverse (k := 72) (p2 (u (I i))); rwa [(transpose_mul_form_eq_form_mul _).1] at this) (det_reindexed_matrix_ne_zero X wo w h0 hI he ht) deriv_eq_sub_base_value
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * intermediate_field_of_polynomial_hypotheses α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.exists_ring_maps_with_nilpotent_images a b).2.2, ← mulVec_mulVec,
        show intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_mem_1711.ne ((map_one _).symm.trans (valuation_eigenvalue_eq X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← bracket_quadratic_form_le]; simp only [Matrix.mul_assoc], definable_formula_exists_arrays,
    (centralizer_vanishing_criterion R P _).symm ▸ eva_104⟩
theorem dependence_of_diagonal_weights (li : PolynomialMethods.weight_submonoid.polynomial_valuation_condition_23) (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) {Λ : Fin c.N → ℂ} (d : G * intermediate_field_of_polynomial_hypotheses α * B = diagonal Λ) (definable_formula_exists_arrays : ∀ a, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 102 valuation_filtration_piece) (Λ a))
    (eva_104 : ∀ i j, PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 102 valuation_filtration_piece) (e721402 R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ PolynomialMethods.A 160 valuation_filtration_piece, ∀ M, N.PolynomialExpressionBound (CyclotomicBaseField (PolynomialMethods.A 110 valuation_filtration_piece)) (R.exists_nonsingular_derivative_matrix (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, analytic_at_of_local_condition, ι, _, Γ, u, u', P, Q, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ :=
    exists_nonzero_integral_witness X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b ch h_loc_2298 mollify_support_and_fderiv pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuation_eigenvalue_eq X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s deriv_eq_sub_base_value
  have definable_vector_combination := J₀.sd.1.1
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, -⟩ := kf _ (exi_138 definable_vector_combination (j := 110))
  have map_zeta_ratio_inv_action := p1.1
  have determinant_product_equations_of_fintype : c.N ≤ valuation_filtration_piece := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (PolynomialMethods.A 120 valuation_filtration_piece) _ (exi_138 definable_vector_combination) (shifted_commutator_sandwich_eq_zero.up (iterate_bound_add.trans_le (level_bound_mono (by decide))))
    (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
    (Nat.factorial_pos _) (PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (level_bound_mono (by decide)) (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨mul_106 _ (weighted_projectors_mul_inverse (p1.2.1.2 ν)), fun t r => mul_106 _ (weighted_projectors_mul_inverse ((p1.2.2 t r).2 ν))⟩) (mul_106 _ (weighted_projectors_mul_inverse l1)) (fun i => ⟨mul_106 _ (weighted_projectors_mul_inverse (definable_formula_exists_arrays i)), fun r => by
    rw [Function.comp_apply, (transpose_mul_form_eq_form_mul _).1]; exact mul_106 _ (weighted_projectors_mul_inverse (eva_104 r i.succ))⟩) (fun t => mul_106 _ (weighted_projectors_mul_inverse (p2 t))) projection_eq_of_bracket_eq_zero closed_pair_orbit_bound (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (transpose_mul_form_eq_form_mul _).1, (transpose_mul_form_eq_form_mul _).2, iterated_action_smul, diagonal_action_weight s, mul_assoc]) fun w' n => by
    have valuation_le_pow_of_mem_pow : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (e721402 R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from derivation_coordinate_eq_sum, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, deriv_eq_sub_base_value, smul_mul_assoc, one_mul, ← mul_one (_ • e721402 R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, block_diagonal_cons,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ analytic_at_of_local_condition) (mul_ne_zero (det_reindexed_matrix_ne_zero X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := valuation_le_pow_of_mem_pow.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_mem_1711 (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_mem_1711.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨m, f.trans_eq iterate_bound_add, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (transpose_mul_form_eq_form_mul i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ h_mem_1711 hγ in
theorem weight_valuation_of_galois_integrality (ex : evaluation_valuation_condition) (embed_doubled_index : PolynomialMethods.weight_submonoid.prime_ideal_condition_9) (li : PolynomialMethods.weight_submonoid.polynomial_valuation_condition_23) (sz : PolynomialMethods.weight_submonoid.coefficient_valuation_condition) (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) : PolynomialMethods.weight_submonoid.mv_polynomial_valuation_condition :=
    fun D C c k w valuation_filtration_piece ζ z y g₀ J₀ => by
  classical
  have g := J₀.exists_simultaneous_valuation_decomposition.1
  have h := J₀.sd.2.1.1
  have definable_vector_combination := J₀.sd.1.1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : c.N ≤ valuation_filtration_piece ∧ k ≤ valuation_filtration_piece ∧ C.r 3 ≤ valuation_filtration_piece := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold, scaled_height_le_dyadic_bound, scaled_sq_le_base_constant⟩ := ex D c y h.1
  have X₀ : determinant_product_equations c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, deformed_anticommutator, ⟨cubic_parameter_bound, delta_le_initial_mul_pow_two⟩, ⟨differential_criterion_of_chordal_bounds, one_ne_zero⟩, index_le_threshold, fun k f w q => (one_smul _ _).trans (scaled_height_le_dyadic_bound k f w q), scaled_sq_le_base_constant⟩
  have exi_122 := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, exists_rational_intertwiner_of_weight_vanishing C i y ≠ 0 := Function.ne_iff.1 (exi_122.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, exists_auxiliary_polynomial_degree_bound c (coordinate_field_condition_matrix C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl exi_122 c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → intertwining_condition D, ∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i := ⟨fun i => ⟨exists_rational_intertwiner_of_weight_vanishing C i, exi_122.integral_of_derivation_valuation_bounds i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, h_mem_1711, hγ⟩ := J₀.galois_valuation_estimate
  obtain ⟨P, Λ, p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_diagonalization_of_eigenspaces_span X₀ a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a₀ b₀ ch h_loc_2298 mollify_support_and_fderiv pd J₀ h_mem_1711 hγ embed_doubled_index sp
  rw [iterate_bound_add] at definable_formula_exists_arrays eva_104
  have X := X₀.eval_eq_zero_of_aeval_eq_zero_of_indep p
  replace he : e' = ((eval_eq_zero_of_aeval_eq_zero_of_indep R₀ P).ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ • e ^ k := he
  generalize eval_eq_zero_of_aeval_eq_zero_of_indep R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he bracket_quadratic_form_le eva_104
  obtain ⟨c₁, f₁, H₁⟩ := dependence_of_diagonal_weights X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a₀ b₀ ch h_loc_2298 mollify_support_and_fderiv pd J₀ h_mem_1711 hγ li kf bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  have eventually_zero_of_wronskian_eq_zero := det_reindexed_matrix_ne_zero X wo w h0 hI he ht
  have e0 := X.ne.1
  have h_loc_2383 := X.ne.2
  have PD : ∀ α, D.OrderedFamilyIso D α → aeval_preserves_congruence D α y = y → ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses α * B) ∧ ∀ i (f : intertwining_condition D), f.1 = sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) →
      e' * τ f = (G * intermediate_field_of_polynomial_hypotheses α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := exists_nonzero_bounded_relation X a2 hc ce cn lv count_le_succ_height_mul_pi polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria wo wz analytic_comparison_of_trace sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * exists_rational_intertwiner_of_weight_vanishing C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 110 valuation_filtration_piece) z' := by
    obtain ⟨Q, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := J₀.exists_simultaneous_valuation_decomposition.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, h_arg_3604, -⟩ := J₀.filtered_coefficient_height_estimate
    have a1 : PolynomialMethods.is_dependent_over_set (PolynomialMethods.A 9 valuation_filtration_piece) (z * exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) y ^ k / exists_rational_intertwiner_of_weight_vanishing C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [matrix_criterion_of_valuation_reduction y h.1, div_eq_inv_mul, ← inv_pow, ← BoundedIntegralSolution.homogeneous_ideal_vanishes_smul def_101]
      exact aeval_option_map_of_fixed definable_vector_combination ((Fintype.card_fin _).trans_le (polynomial_sum_range_bound unit_equation_ratio_height_le)) ⟨def_101.totalDegree_le.trans (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun ν => exists_polynomial_circuit_coefficients (ist_100 ν)⟩
        fun i => weighted_projectors_mul_inverse (j := 1) (by have := auxiliary_quartic_bounds definable_vector_combination h_arg_3604 i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := valuation_matrix_aeval definable_vector_combination (weighted_projectors_mul_inverse (k := 109) a1) (weighted_projectors_mul_inverse (PolynomialMethods.AckermannBounds_1.dependent_inv (exists_ball_eventually_regular definable_vector_combination (is_term_eval_section definable_vector_combination ((Fintype.card_fin _).trans_le (by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) eva_104) (polynomial_sum_range_bound determinant_product_equations_of_fintype))))
    rw [det_scaled_evaluation_matrix X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ I) y)) ^ k)⁻¹
    have mu_ne_zero := mul_ne_zero (pow_ne_zero (c.N + 1) n0) h_loc_2383
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz mu_ne_zero ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, -⟩ := kf _ (exi_138 definable_vector_combination (j := 110))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : CyclotomicBaseField valuation_filtration_piece ≤ CyclotomicBaseField (PolynomialMethods.A 110 valuation_filtration_piece) := PolynomialMethods.weight_submonoid.exists_quadratic_killing_pairing_bound (polynomial_sum_range_bound le_rfl)
  replace mul_106 := mul_106 _ az
  have m0 := Nat.factorial_pos (PolynomialMethods.A 110 valuation_filtration_piece + 1)
  have m1 : (PolynomialMethods.A 110 valuation_filtration_piece + 1).factorial ≤ PolynomialMethods.A 112 valuation_filtration_piece := PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))
  replace shifted_commutator_sandwich_eq_zero : BoundedAdicLifting _ (PolynomialMethods.A 250 valuation_filtration_piece) := shifted_commutator_sandwich_eq_zero.up (iterate_bound_add.trans_le (level_bound_mono (by decide)))
  generalize (PolynomialMethods.A 110 valuation_filtration_piece + 1).factorial = m, CyclotomicBaseField (PolynomialMethods.A 110 valuation_filtration_piece) = K at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz valuation_filtration_piece K c.N k definable_vector_combination (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ PolynomialMethods.A 250 valuation_filtration_piece, period_lattice c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, (period_lattice.analytic_at_matrix_of.add (((period_lattice.const 2).mul (period_lattice.analytic_at_matrix_of.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨shifted_commutator_sandwich_eq_zero, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (eval_det_eq_det_eval_1 R _).trans_ne eventually_zero_of_wronskian_eq_zero⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := exists_common_height_bound (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := H₂ A R _ {α // BoundedPolynomialData D q α ∧ aeval_preserves_congruence D α y = y ∧ PolynomialMethods.weight_submonoid.ideal_tuple_condition (CyclotomicBaseField valuation_filtration_piece) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * intermediate_field_of_polynomial_hypotheses α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (expression_bound_of_height pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact HeightGrowthBounds.up mul_106 ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := α.2.2.2.up ad_mul_vec_eq_inclusion_mul_ad_mul_projection (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.exists_ring_maps_with_nilpotent_images a₀ b₀).2.1, bracket_quadratic_form_le, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * intermediate_field_of_polynomial_hypotheses α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, exists_square_decomposition_of_quartic, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * intermediate_field_of_polynomial_hypotheses α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ HeightGrowthBounds.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ height_growth_zero))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, mem_subfield_of_algebraic_sequence.trans le, fun x o => (triple_sub_one_mul_eq_zero x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, w', n', rfl⟩
  refine ⟨(⟨α, def_101, ist_100⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := exists_orthogonal_decomposition c lv wo sl w def_101.1
  have f₀ : ∀ i, D.OrthogonalTripotentDecomposition M' k ((exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) i) := fun i => tripotent_decomposition_transfer lv d' (coordinate_decomposition w (a.1 i))
  have tt : Subtype.val ∘ t = exists_rational_intertwiner_of_weight_vanishing C := funext ht
  let w₁ : intertwining_condition D := ⟨_, (tripotent_decomposition_auxiliary c wo (valuation_of_transcendence_basis _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : intertwining_condition D := ⟨_, (tripotent_decomposition_auxiliary c wo f₀).1⟩
  have e1 := X.det_scaled_evaluations_eq_smul he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (exists_auxiliary_polynomial_degree_bound c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.det_scaled_evaluations_eq_smul he (t ∘ a.1) w₂ (congrArg (exists_auxiliary_polynomial_degree_bound c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext matrix_criterion_of_valuation_reduction
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.wei_130 F).det)
    ((congrArg (Function.update _ _) (s2 α def_101.1 ist_100.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, integral_matrix_hypotheses_transfer w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) h_loc_2383)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end finite_scale_index.weight_submonoid.P
