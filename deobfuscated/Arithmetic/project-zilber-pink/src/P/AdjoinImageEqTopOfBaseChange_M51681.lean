import P.EqOfRatLinearForms_M54772

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
open Matrix Finset finite_scale_index.has_prescribed_valuation_exponents finite_scale_index.L finite_scale_index.BinaryPolynomial_1.A Filter Topology
variable {D : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}
theorem denominator_antitone (h : U ≤ V) : D.exists_common_valuation_denominator V ≤ D.exists_common_valuation_denominator U := denominator_matrices_commute (h.trans (denominator_matrices_commute le_rfl))
theorem faithful_killing_representation (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (h : D.lie_subspace_compatible U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.exists_common_valuation_denominator U := by
  obtain ⟨N, is_compatible_lie_extension, exi_145⟩ := (count_le_succ_height_mul_pi D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := fib_100.exists_common_denominator_pair e e
  obtain ⟨b, m, o⟩ := exi_145 A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, mem_matrix_centralizer_iff.2 fun u p => local_approximation_bound.eq_zero_of_residue_pairings h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [ad_skew_adjoint, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem exists_basis_with_residue_control (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (Y : y ∈ D.X) : ∃ U x, D.ultrafilter_bounded U y ∧ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ D.complex_matrix_function_condition x ∧
    D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subobject_of_weighted_submodule y ≤ U ⊔ D.subobject_of_weighted_submodule x ∧ D.subobject_of_weighted_submodule y ≤ adjoint_conjugate_bracket_coordinates y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) → (∀ s ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)), e ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := small_range_sequence_of_det Y
  obtain ⟨U, le, t, w⟩ := (lie_normalizer_reduction_1 D _ y).1 (lie_compatible_of_small_range A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (polynomial_continuity_condition_holds_1 D).2.2 _ y A⟩
  have lx : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := (weighted_monomial_mem D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.exists_common_valuation_denominator U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((local_approximation_bound.real_cast_bilinear_form a c).symm.trans (mul_vec_eq_zero_of_det_ne_zero U ((lie_normalizer_reduction_1 D U y).2 t).2.1 _ (rational_cast_mem_real_span p) _ (rational_cast_mem_real_span q)))
  have galois_valuation_estimate : ∀ a ∈ D.subobject_of_weighted_submodule y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ derivation_residue_set U}) ⟨fun a p b q => k.2 fun u r => by
      rw [exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), mem_real_span_of_rational_duals.2 fun φ => k.2 fun u r => by
        rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec]; exact neg_mem (mem_real_span_of_rational_duals.1 (t.1.2.2 u r) φ)⟩ p)
  have exists_integral_commutator_expansion : ∀ a ∈ U ⊔ D.subobject_of_weighted_submodule x, ∀ b ∈ U ⊔ D.subobject_of_weighted_submodule x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [ad_add_3, add_mulVec, mulVec_add (ad D.L ℚ a), mem_matrix_centralizer_iff.1 (compatible_lattice_action_lift c.2 r) a p', add_zero, ad_mul_vec_eq_neg_swap a]
    exact add_mem (galois_valuation_estimate _ (sup_le le lx q) u z) (neg_mem (galois_valuation_estimate _ (lx p') v q'))
  have l1 : D.subobject_of_weighted_submodule y ≤ U ⊔ D.subobject_of_weighted_submodule x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (exists_integral_commutator_expansion a p b q), by
    rw [derivation_residue_sup]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (small_range_sequence_of_det c.1).2.2⟩
  have exists_square_decomposition_of_quartic : D.subobject_of_weighted_submodule y ≤ adjoint_conjugate_bracket_coordinates y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := faithful_killing_representation count_le_succ_height_mul_pi t.1 (galois_valuation_estimate a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, mem_matrix_centralizer_iff.2 fun b s => local_approximation_bound.eq_zero_of_residue_pairings t.1 (exists_integral_commutator_expansion b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [ad_skew_adjoint, scaled_pairing_comm, ad_mul_vec_eq_neg_swap, o _ (neg_mem (galois_valuation_estimate b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, exists_square_decomposition_of_quartic, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := faithful_killing_representation count_le_succ_height_mul_pi t.1 n
  have shifted_commutator_sandwich_eq_zero := sub_mem k (denominator_matrices_commute le_rfl (le q))
  have mul_106 : e - u ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := denominator_matrices_commute (exists_square_decomposition_of_quartic.trans (sup_le (inf_le_right.trans (denominator_matrices_commute inf_le_left)) (denominator_matrices_commute inf_le_right))) ⟨shifted_commutator_sandwich_eq_zero, r⟩
  have := s2 _ ((s1 _).1 mul_106) ((local_approximation_bound.real_cast_bilinear_form _ _).trans (by rw [sub_dotProduct, z _ ⟨mul_106, shifted_commutator_sandwich_eq_zero⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (eta_100 : polynomial_relation_condition_18) (P : PadicComplexValuation l) (t1 : polynomial_family_property_1) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) {S : DerivationEmbeddingInvariance} {σ : InvariantTensorStabilizer} {g g' : transform_compatible D.n ℚ_[l]} {X X' : complex_coordinate_condition D.n ℚ_[l]}
include eta_100 t1 local_condition_of_not_dvd
theorem adjoin_image_eq_top_of_base_change (r : PlaneCurveParametrizationData (S.C D) y σ g X) (t : D.ultrafilter_bounded U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) := by
  have d := coefficient_bound_of_algebraic_independence eta_100 P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (ad_mul_vec_eq_neg_swap _ _).trans (congrArg _ (map_ad_mul_vec_3 (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (mem_rat_span_iff_forall_linear.1 (d.int d (B := 1) (fun a p => ⟨s.operator_relations_of_anticommutation (local_condition_of_not_dvd D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), mem_matrix_centralizer_iff.2 fun a p => by rw [e, d.map_coefficients_of_algebra_compatibility (r.1.exists_base_coordinates_of_galois_stable_line t1 a p), linear_map_comp_zero, neg_zero]⟩
theorem fraction_field_evaluation (pl : valuation_conditions_comap_iff) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (lv : F.CanonicalHeights_1) (c2 : F.card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : F.vanishing_of_many_curve_points_2) (m0 : fib_100.integer_exponent_data) (r : PlaneCurveParametrizationData (S.C D) y σ g X) (r' : PlaneCurveParametrizationData (S.C D) x σ g' X')
    (t : D.ultrafilter_bounded U y) (m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) {s} (s1 : s ∈ D.exists_common_valuation_denominator U) (s2 : s ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) (mul_vec_eq_zero_of_det_ne_zero : s ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x)) {π} (p : IsScaledOrthogonalProjection π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, wed_100⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have relation_idempotent_presentation := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (wed_100 a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact valuation_aeval_le_height_pow v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : transform_compatible D.n ℚ_[l], SurjectiveParabolicLieEndomorphism D.L G → G *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ s = eigenvalue_valuation_eq_of_integral_left_mul _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (eigenvalue_valuation_eq_of_integral_left_mul _ s))
    simp only [f, Matrix.map_mul, valuation_bound_of_canonical_data, transform_germ_unique] at this
    exact this)
  have cF : ∀ G : transform_compatible D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.norm_kronecker_eq_mul 3, homogeneous_frobenius_lift l γ.1 *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ s = eigenvalue_valuation_eq_of_integral_left_mul _ s → (mat_100 (π.map e) ((homogeneous_frobenius_lift l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (homogeneous_frobenius_lift l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← bordered_matrix_identity b (killing_det_ne_zero D.mem) (transpose_mul_form_mul_eq_1 a) p.1 (z ▸ cm _ (mul_ad_eq_ad_mul a) f) p.2, det_map_compatibility, ← z]; rfl
  have f := r.1.exists_base_coordinates_of_galois_stable_line t1 s s2
  have f' := r'.1.exists_base_coordinates_of_galois_stable_line t1 s mul_vec_eq_zero_of_det_ne_zero
  have a := cF _ (cm _ r.1.rational_matrix_bound_base f)
  have a' := cF _ (cm _ r'.1.rational_matrix_bound_base f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, evr_100, blm_100, -, def_100⟩ := (exists_alg_equiv_of_fixed_values S D σ y y u k).2.2 U t
  have par_102 := (curve_point_vanishing_of_fiber_hypotheses D _ σ y y u U _ k ((curve_point_vanishing_of_fiber_hypotheses D _ σ y y u U U k (local_condition_of_not_dvd D _ σ y u U k t)).2.1 U' evr_100)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left par_102).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (blm_100.trans_le par_102))
  obtain ⟨x', -, v, kronecker_mul_vec_apply_1, auxiliary_height_bound⟩ := def_100 x m
  choose! γ g1 g2 lift_compatibility_of_intertwining using auxiliary_height_bound
  obtain ⟨β, polynomial_matrix_data_1, -, ideal_polynomial_data⟩ := (m0 D (fib_100.graded_matrix_ring (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [local_approximation_bound.one_matrix_action])
  obtain ⟨w, kw, differential_subsystem_condition⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, CompatibleLevelOperators⟩ := exists_adic_limit_1 (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((CompatibleLevelOperators.mul T).symplectic_similitude_restriction (u' := fun _ => 1) differential_subsystem_condition)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h_loc_14934 : converges_adically (fun N => (γ N).1) (homogeneous_frobenius_lift l β.1 * g' * h) := ((converges_adically.mul (u := fun _ => β.1) tendsto_const_nhds T').mul CompatibleLevelOperators).symplectic_similitude_restriction fun N is_compatible_lie_extension =>
    fib_100.descends_to_subfield.conjugate_period_lattice_iff_local.2 (by
      have := fib_100.descends_to_subfield.conjugate_period_lattice_iff_local.1 (differential_subsystem_condition N is_compatible_lie_extension)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← fib_100.descends_to_subfield.conjugate_period_lattice_iff_local.1 (ideal_polynomial_data N is_compatible_lie_extension), Units.val_one, mul_one, fib_100.descends_to_subfield.conjugate_period_lattice_iff_local.1 (lift_compatibility_of_intertwining N is_compatible_lie_extension), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, homogeneous_frobenius_lift l (γ (l ^ k)).1 *ᵥ eigenvalue_valuation_eq_of_integral_left_mul _ s = eigenvalue_valuation_eq_of_integral_left_mul _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (transcendence_basis_specialization_step (l := l) k)) t (g2 _ (transcendence_basis_specialization_step (l := l) k))).2 s s1, ← reduction_mul_vec]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have exists_support_pairing := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h_loc_14934) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have is_homogeneous_det_1 := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map relation_idempotent_presentation).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp h_loc_14934) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (transcendence_basis_specialization_step (l := l) k)) (fγ k)).symm)
  have q : homogeneous_frobenius_lift l β.1 * g' * h * g = homogeneous_frobenius_lift l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : transform_compatible D.n ℚ_[l] => (mat_100 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, local_mean_square_map_mul i a, det_mul, show (mat_100 (π.map e) ((homogeneous_frobenius_lift l β.1 * g' * h).map (e.comp P.j))).det = 1 from is_homogeneous_det_1,
    Matrix.map_mul, local_mean_square_map_mul i a', det_mul, d1 β polynomial_matrix_data_1 (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact exists_support_pairing), one_mul, one_mul] at this
  have L := ratio_closure_det_trace n1 ((coefficient_bound_of_algebraic_independence eta_100 P r.2).map relation_idempotent_presentation) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← valuation_bound_of_canonical_data, ← valuation_bound_of_canonical_data, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (ratio_closure_det_trace n1 ((coefficient_bound_of_algebraic_independence eta_100 P r'.2).map relation_idempotent_presentation) i a')
theorem abs_val_form_le (pl : valuation_conditions_comap_iff) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (c2 : F.card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : F.vanishing_of_many_curve_points_2) (m0 : fib_100.integer_exponent_data) (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition)
    (a : PlaneCurveParametrizationData (S.C D) y σ g X) (a' : PlaneCurveParametrizationData (S.C D) x σ g' X') (t : D.ultrafilter_bounded U y) (m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) (lx : D.subobject_of_weighted_submodule x ≤ D.subobject_of_weighted_submodule y) (le : U ≤ D.subobject_of_weighted_submodule y)
    (homogeneous_relation_matrix : RankedValueSpace.root_coordinate_condition_2 D V x) (lt : D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) ≤ V) (bounded_polynomial_projection : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) → (∀ s ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)), e ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ exists_uniform_bound_of_small_sq_integral U := mem_cell_iff_scaled_bounds.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := valuation_comparison_of_linear_forms sep weighted_projectors_mul_inverse homogeneous_relation_matrix
  obtain ⟨evr_100, blm_100⟩ := adjoin_image_eq_top_of_base_change eta_100 P t1 local_condition_of_not_dvd a t φ
  obtain ⟨def_100, par_102⟩ := adjoin_image_eq_top_of_base_change eta_100 P t1 local_condition_of_not_dvd a' (((lie_normalizer_reduction_1 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine bounded_polynomial_projection _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (evr_100 u p) (def_100 u p)) (e ▸ sub_mem blm_100 (denominator_antitone (denominator_antitone lx) par_102)) fun s p => ?_
  have q := complexification_mem_extended_subspace (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ eigenvalue_valuation_eq_of_integral_left_mul ℂ s = 0 := by
    rw [dot_killing_mul_vec_eq_trace_2, ← mul_one (ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (eigenvalue_valuation_eq_of_integral_left_mul ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨ist_101, ite_101⟩ := map_ring_bifiltration_exp_mul_exp _ (filter_subset (ω · (eigenvalue_valuation_eq_of_integral_left_mul ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, ad_sub_1, sub_mul, trace_sub, fraction_field_evaluation eta_100 P t1 local_condition_of_not_dvd pl exists_alg_equiv_of_fixed_values lv c2 curve_point_vanishing_of_fiber_hypotheses m0 a a' t m (denominator_antitone le p.1) p.1
        (denominator_antitone lx p.1) ist_101 fun Z n => ite_101 Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show scaled_mul_mem_filtration D.L ℂ = map_mod_principal ℂ (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, reduction_mul_vec, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 local_condition_of_not_dvd eta_100
theorem valued_lie_reduction (pl : valuation_conditions_comap_iff) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (c2 : F.card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : F.vanishing_of_many_curve_points_2) (m0 : fib_100.integer_exponent_data) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29)
    (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (fin : complex_family_condition) (g_of_lefschetz_and_symmetric_operators : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (ln : multivariate_polynomial_valuation_condition) (S : DerivationEmbeddingInvariance) : prime_valuation_of_even_theta S := by
  intro eta_100 exists_alg_equiv_of_fixed_values _ t1 local_condition_of_not_dvd en rc D y k l _ P h
  classical
  refine ⟨?_, lie_residual_subalgebra eta_100 P, fun k' a _ => residual_independent_of_field eta_100 P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, exists_square_decomposition_of_quartic, bounded_polynomial_projection⟩ := exists_basis_with_residue_control count_le_succ_height_mul_pi lie_normalizer_reduction_1 polynomial_continuity_condition_holds_1 weighted_monomial_mem h.1
  obtain ⟨k', h', -⟩ := (g_of_lefschetz_and_symmetric_operators D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := transfer_of_closed_preimages eta_100 t1 integral_base_of_positive_level fin g_of_lefschetz_and_symmetric_operators weighted_monomial_mem en ln rc D x k' l P h' c
  obtain ⟨𝔱, homogeneous_relation_matrix, lt⟩ := exists_root_extension c.1 (U := D.subobject_of_weighted_submodule x ⊔ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y))) (derivation_residue_set_le_iff.2 le_sup_left (small_range_sequence_of_det c.1).2.2)
    (sup_le_denominator_closure (compatible_lattice_action_lift c.2) (inf_le_right.trans (denominator_antitone inf_le_left)) (lx.trans (denominator_matrices_commute inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := valuation_comparison_of_linear_forms sep weighted_projectors_mul_inverse homogeneous_relation_matrix
  have transfer_definable_iff_from_distinguished_model : ∀ {σ g X g' X'}, PlaneCurveParametrizationData (S.C D) y σ g X → PlaneCurveParametrizationData (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ exists_uniform_bound_of_small_sq_integral U := fun a a' =>
    abs_val_form_le eta_100 P t1 local_condition_of_not_dvd pl exists_alg_equiv_of_fixed_values lv lie_normalizer_reduction_1 c2 curve_point_vanishing_of_fiber_hypotheses m0 sep weighted_projectors_mul_inverse a a' t m lx le homogeneous_relation_matrix (le_sup_right.trans lt) bounded_polynomial_projection
  have extend_with_witnesses : lie_residual_commutes (S.C D) k y P ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) := both eta_100 P integral_base_of_positive_level fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (mem_complexification_mono le (transfer_definable_iff_from_distinguished_model a a')) (mem_complexification_mono lx (H1 q))
  refine ⟨extend_with_witnesses, fun s n w η hw hz => ?_⟩
  have dou_100 : exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ exists_uniform_bound_of_small_sq_integral 𝔱 := mem_complexification_mono ((le_inf inf_le_right (inf_le_left.trans (denominator_matrices_commute le_rfl))).trans (le_sup_right.trans lt))
  have matrix_lattice_of_coprime_level : exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) ≤ exists_uniform_bound_of_small_sq_integral 𝔱 := mem_complexification_mono (le_sup_left.trans lt)
  obtain ⟨T, affine_combination_mem_target⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (affine_combination_mem_target.1 u).1).2.1) ⟨b, affine_combination_mem_target.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (dou_100 u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ matrix_to_derivation_polynomial D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (affine_combination_mem_target.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (affine_combination_mem_target.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (dou_100 p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((affine_combination_mem_target.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have dyadic_weighted_fiber_estimate : U ≤ D.aev_100 (D.subobject_of_weighted_submodule y) := ((lie_normalizer_reduction_1 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have spe_100 : exists_uniform_bound_of_small_sq_integral U ≤ LinearMap.ker Λ := linear_map_mem_of_span fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (eigenvalue_valuation_eq_of_integral_left_mul ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← reduction_mul_vec, map_mod_principal, valuation_bound_of_canonical_data, ad_mul_vec_eq_commutator, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ b)), ← ((map_ring_bifiltration_exp_mul_exp _ fun _ u => (affine_combination_mem_target.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ω c' z ≠ η i z := by_contra fun e => o (affine_combination_mem_target.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, dou_100 v, fun e' => e (e' ▸ (affine_combination_mem_target.1 u).2 z v), commute_of_linear_images (adjoint_vanishes_on_orthogonal inf_le_right (complexification_mem_extended_subspace q) v)⟩) (dyadic_weighted_fiber_estimate p)
  choose v wed_100 using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have finite_prime_condition_of_max_valuation_diff : ∀ t ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (matrix_lattice_of_coprime_level p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (affine_combination_mem_target.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      wed_100 ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (affine_combination_mem_target.1 j.2.2).1).2.2.2 z (matrix_lattice_of_coprime_level p)).1, smul_mulVec]⟩)
    (fun a p => (finite_prime_condition_of_max_valuation_diff a (H1 p)).trans (both eta_100 P integral_base_of_positive_level fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (mem_sup_iff_sub_mem (mem_complexification_mono exists_square_decomposition_of_quartic (extend_with_witnesses q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (spe_100 p2)) (spe_100 (transfer_definable_iff_from_distinguished_model a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (mem_complexification_mono dyadic_weighted_fiber_estimate p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le spe_100 (fun t q => (finite_prime_condition_of_max_valuation_diff t q).symm.trans (this q)) (mem_sup_iff_sub_mem (mem_complexification_mono (inf_le_left.trans l1) p)))
theorem lie_normalizer_reduction_bound (pl : valuation_conditions_comap_iff) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (c2 : F.card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : F.vanishing_of_many_curve_points_2) (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (m0 : fib_100.integer_exponent_data) (k : fib_100.K)
    (matrix_reduction_of_auxiliary_bounds : fib_100.differential_continuity_condition_35) (canonical_height_estimate : fib_100.even_theta_number_field_differential_condition) (pc : fib_100.joint_weight_filtration) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (fin : complex_family_condition) (g_of_lefschetz_and_symmetric_operators : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (S : DerivationEmbeddingInvariance) :
    prime_valuation_of_even_theta S := valued_lie_reduction pl lv count_le_succ_height_mul_pi lie_normalizer_reduction_1 polynomial_continuity_condition_holds_1 c2 curve_point_vanishing_of_fiber_hypotheses m0 integral_base_of_positive_level weighted_monomial_mem sep weighted_projectors_mul_inverse fin g_of_lefschetz_and_symmetric_operators (level_correspondence_compatibility_1 map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate pc) S

end finite_scale_index.BinaryPolynomial_1.prime_bound_condition_1
