import P.ExistsThetaMemMulWithSmulIdentity_M77101
import P.ExistsEmbeddingTranscendentalImage_M45664

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex finite_scale_index.L finite_scale_index.LT finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module finite_scale_index.fib_100 finite_scale_index.indexed_polynomial_row.R
open polynomial_differentiation_condition_1 (com_124)
open NormedSpace (exp)
variable {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {k : Equ_100} {y : complex_coordinate_condition D.n ℝ} {U V W : RootCorootAxioms D.n} {e : transform_compatible D.n ℂ}
theorem exists_finite_dimensional_coordinate_algebra (c2 : F.card_common_zeros_le_of_not_dvd) (m0 : integer_exponent_data) (integral_base_of_positive_level : multivariate_polynomial_condition_29) : number_field_minpoly_condition_3 := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.exists_finite_valuation_neighborhood canonical_heights c2 m0 integral_base_of_positive_level h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.valuation_le_one_of_aut h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => conjugate_period_lattice_trans ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (conjugate_period_lattice_of_dvd_1 (dvd_mul_left M 3) (q σ (mem_stabilizer_iff_1.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : polynomial_base D.n K) : ∃ M : polynomial_base D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : complex_coordinate_condition D.n ℂ →ₛₗ[f] complex_coordinate_condition D.n K),
    fun _ => .rfl⟩
theorem commutator_mem_chart (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D V), ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), exists_integral_commutator_expansion D.L a b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D W) :=
  commutator_mem_of_ad_mem fun a u b v => by
    rw [ad_mul_vec_eq_neg_swap]
    exact neg_mem (adjoint_mem_linearized_chart (fun a u => by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (adjoint_mem_linearized_chart (fun b v => le_linearized_chart (h a u b v)) b v)) a u)
theorem mul_vec_mem_chart_submodule {X : transform_compatible D.n ℂ} (c : X ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), X *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) := invariant_subspace_mul_vec (fun _ w => complexified_image_mem_chart w) c
theorem bounded_multiplier_of_cell_bounds (ty : linearized_chart_valuation_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (ex : embedded_point_condition D U y) (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (h : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e) {M : polynomial_base D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), exists_integral_commutator_expansion D.L a b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) : Set _)),
      Lie.ProductFieldAutomorphism D.L g ∧ ∀ a ∈ M, exists_integral_commutator_expansion D.L (σ ∘ (g *ᵥ (-I • block_mem_lie_algebra_iff y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨bifiltration_and_deriv_compatibility_of_over, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6⟩ := uniform_bounds_of_certificates D _ y (lie_compatible_chart ex.1.1) bifiltration_and_deriv_compatibility_of_over
  obtain ⟨-, ε, σ, _, ν, i, -, h_le_8372, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (matrix_condition_iff_auxiliary.2 h) v1 v2 v3 le_mul_pow_succ_of_div_le integer_height_one_prime v6
  replace h_le_8372 : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (eval_two_relation_of_algebraic_coefficients D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) h_le_8372
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := t σ
  obtain ⟨Y, AnalyticPolynomials_1, DedekindArithmetic_10⟩ := (MatrixNorm_1.symplectic_matrix_identity D V y (lie_compatible_of_small_range v1) x).1 v3
  obtain ⟨G, integral_projection_criterion, cg, exists_uniform_factorial_threshold⟩ : ∃ G, Lie.ProductFieldAutomorphism D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • block_mem_lie_algebra_iff x)) = σ ∘ (g *ᵥ (-I • block_mem_lie_algebra_iff y)) := by
    have contract_wedge := mul_eq_one_comm.1 (exp_mul_exp_neg (ad D.L ℝ Y))
    rw [← ad_neg_2] at contract_wedge
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, product_automorphism_map σ.toRingHom ((lie_matrix_submonoid D.L).mul_mem g2 (product_automorphism_map ofRealHom
      ⟨.of_mul_eq_one _ contract_wedge, map_exp_ad_eq_conj _⟩)), fun X u => forall_of_comp_automorphism σ fun v => ?_, by
        rw [← theta_data_image, ← mulVec_mulVec, mulVec_smul _ _ (block_mem_lie_algebra_iff x), ← complexify_mul_vec_1, DedekindArithmetic_10, mulVec_mulVec y, contract_wedge, one_mulVec]⟩
    have q : ∀ a ∈ exists_uniform_bound_of_small_sq_integral V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => galois_comp_mem_root_set τ).commute_local_parameter_pow s
          (commutator_mem_of_ad_mem v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact chain_matrix_conditions_iff_descends.1 (coeff_ratio_map σ.symm.toRingHom h_le_8372) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (mem_complexification_mono (transform_subobject_le_lie v1) w)).mul_right
      (pow_commutator_linear_remainder (ad_complexification (L := D.L) (-Y) ▸ (q _ (block_mem_of_residue (neg_mem AnalyticPolynomials_1))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← theta_data_image, ← theta_data_image, ← theta_data_image, ← theta_data_image,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have compatible_lift_of_unit_eval := mulVec_injective_iff_isUnit.2 integral_projection_criterion.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, dot_product_singleton_words⟩ := con_105 le_mul_pow_succ_of_div_le.1 le_mul_pow_succ_of_div_le.2.2 σ
  generalize σ ∘ (-I • block_mem_lie_algebra_iff x) = μ at d exists_uniform_factorial_threshold m1 dot_product_singleton_words
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (eigenspace_dimension_drop (W := M.comap G.mulVecLin) (fun v => ?_) (h.commute_local_parameter_pow s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ deformed_anticommutator), fun z => cubic_parameter_bound (compatible_lift_of_unit_eval (z.trans (mulVec_zero G).symm))⟩
  · simp only [ad_rat_cast h_le_8372, ← mulVec_mulVec, ← ad_mul_vec_coordinates h_le_8372, ii]
    exact congrArg _ (dot_product_singleton_words v)
  · rw [exists_integral_commutator_expansion, ad_rat_cast h_le_8372, ← mulVec_mulVec]
    exact mul_vec_mem_chart_submodule h_le_8372 _ (commutator_mem_of_ad_mem v2 μ (mem_complexification_mono v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion integral_projection_criterion.2, cg ε (.inr rfl), exists_uniform_factorial_threshold, ad_rat_cast h_le_8372, ← mulVec_mulVec]
    exact c ε h_le_8372 _ (lift_compatibility_of_intertwining _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => compatible_lift_of_unit_eval (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion integral_projection_criterion.2, ad_mul_vec_eq_neg_swap, mulVec_sub, ce, ad_sub_1, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.arithmeticAction_1 s (n _ u) ((ce a).symm.trans (congrArg _ ((mem_idempotent_range_iff_fixed h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (product_automorphism_inv integral_projection_criterion).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), compatible_lift_of_unit_eval ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem prime_matrix_of_polynomial_relation (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (on : Sym_100.local_automorphism_compatibility_criterion) (transform_polynomial_pair : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (X : indexed_polynomial_row.Ext S) (ty : linearized_chart_valuation_condition) (eta_100 : polynomial_relation_condition_18)
    (mul_mem_both : pair_of_lie_weight_reduction) (exists_finite_level_representatives : minimal_polynomial_prime_condition S) (integrable_fderiv_smul : (S.C D).GeneratedFunctionAlgebra k y) (ex : embedded_point_condition D U y) (exi_136 : FiniteEvaluationScheme D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, exists_homogeneous_polynomial_over_algebra ℚ_[l] x ∈ exists_simple_lie_retract l (S.C D) k y := by
  obtain ⟨D₁, φ, lie_hom_of_commutator, weierstrass_invariants_and_torsion_mem, H⟩ := finite_evaluation_comparison (l := l) on transform_polynomial_pair integral_base_of_positive_level mul_mem_both exists_finite_level_representatives X eta_100 ex exi_136 integrable_fderiv_smul
  obtain ⟨σ₀⟩ := IntegralBases.uniformization_comparison_of_kernel_and_action l
  obtain ⟨𝔏, h_arg_12362⟩ := pull σ₀.toRingHom (transcendence_basis_specialization_step l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : complex_coordinate_condition D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = ack_lower_bounds l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (ack_lower_bounds l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 ex.1
  have am := small_range_sequence_of_det integrable_fderiv_smul.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, exists_integral_commutator_expansion D.L a b ∈ 𝔏 := fun a u b v => (h_arg_12362 _).2 (by
    rw [map_matrix_mul_vec_1, map_matrix_ad]; exact E7.lie_compatible_iff_le_normalizer.1 (specialization_le_spanning_closure tendsto_padic_of_pow_dvd_sub ((h_arg_12362 a).1 u)) _ ((h_arg_12362 b).1 v))
  have dl : D.aev_100 (D.subobject_of_weighted_submodule y) ≤ D.subobject_of_weighted_submodule y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := commutator_mem_chart fun a u => mem_centralizer_bot_iff.1 (transform_subobject_le_lie (small_range_sequence_of_admissible ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, adjoint_translation_formula⟩ := s.exists_approx_of_decomposition_invariant
  refine fun x u => mem_of_base_change_mem_span (B := weighted_integrality_condition l) (Set.mem_of_eq_of_mem ((homogeneous_substitution_comp (ack_lower_bounds l) x).trans (homogeneous_substitution_comp σ₀.toRingHom x).symm) ((h_arg_12362 _).1 ?_))
  rw [← rational_to_complex_eq_base_change, ← adjoint_translation_formula _ (R.ex_mem_closed_unit_ball (le_linearized_chart u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have h_loc_18639 : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ exists_uniform_bound_of_small_sq_integral (transcendental_div_of_algebraic_independent D (D.subobject_of_weighted_submodule y) (D.subobject_of_weighted_submodule y) ⊓ D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y))) ⊓ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))).map e.mulVecLin :=
    exists_theta_mem_mul_with_smul_identity s h lie_hom_of_commutator weierstrass_invariants_and_torsion_mem κ (P := fun a₁ => ∃ g ∈ eventual_transform_set l (S.C D) k y, ∃ a, RationalMatrixFamilyBounds D.L g a ∧ ad D.L ℚ_[l] a * minpoly_eq_of_monic_irreducible ℚ_[l] φ = minpoly_eq_of_monic_irreducible ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, map_matrix_ad, map_minpoly_matrix] at r'
        have z : ∀ b ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), exists_integral_commutator_expansion D.L (κ ∘ a - minpoly_eq_of_monic_irreducible ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := mul_vec_mem_of_span (V := ⊥) fun b v => substitution_mem_of_mem_span
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - minpoly_eq_of_monic_irreducible ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := weierstrass_invariants_and_torsion_mem.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← rat_matrix_mul_vec_scalar_extension, ← ad_mul_vec_coordinates (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)), ← rat_matrix_mul_vec_scalar_extension,
              mulVec_mulVec (exists_homogeneous_polynomial_over_algebra ℂ c), ad_sub_1, Matrix.sub_mul, r', lie_hom_of_commutator.derivation_valuation_bound_mono ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : minpoly_eq_of_monic_irreducible ℂ φ *ᵥ (κ ∘ a₁) ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) := complex_coordinates_belong_to_neighborhood (V := (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)).comap (minpoly_eq_of_monic_irreducible ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, rat_matrix_mul_vec_scalar_extension, ← rational_to_complex_eq_base_change]; exact R.ex_mem_closed_unit_ball (le_linearized_chart (weierstrass_invariants_and_torsion_mem.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(h_arg_12362 _).2 (hκ a ▸ comp_mem_specialization (lie_mem' m q)), iterated_denominator_identity t1 X.transcendence_basis_specialization_step.2.2.2.2.1 integrable_fderiv_smul.1 m q κ⟩, E7.lie_compatible_iff_le_normalizer.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.faithful_killing_representation fun b => (h.uniform_bound_self_adjoint_integral_matrix _ b).trans (s.eve_101 _ (fun c v => by
            rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [exists_integral_commutator_expansion, ad_sub_1, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → exists_integral_commutator_expansion D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D (D.aev_100 (D.subobject_of_weighted_submodule y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := h_loc_18639 b
    obtain ⟨a', p', q'⟩ := h_loc_18639 b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, commutator_mem_of_ad_mem (bracket_block_matrix_formula (lie_compatible_of_small_range am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.lie_compatible_iff_le_normalizer.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D (D.aev_100 (D.subobject_of_weighted_submodule y)))).map e.mulVecLin := by
    obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => deformed_anticommutator (h.eq_zero_of_fixed_commutator_vanishes s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.arithmeticAction_1 s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.eval_eq_zero_of_mapped_theta_vanishing b (p ▸ h.le b) x x1) q
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ : ∃ x ∈ 𝔏 ⊓ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D (D.aev_100 (D.subobject_of_weighted_submodule y))), e *ᵥ x = x ∧ x ≠ 0 := bounded_multiplier_of_cell_bounds ty uniform_bounds_of_certificates ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(h_arg_12362 _).2 (by rw [map_matrix_mul_vec_1]; exact mul_vec_mem_specialization (coeff_ratio_map _ c) _ ((h_arg_12362 a).1 u.1)), mul_vec_mem_chart_submodule c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, int_109, q, -, H⟩ := exists_spanning_coordinates X.transcendence_basis_specialization_step.2.2.2.1 integrable_fderiv_smul (σ.trans σ₀)
      have m := prod_exp_mem (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (int_109 i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => block_mem_of_residue) (int_109 i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, prod_exp_mem (P := lie_matrix_submonoid D.L) (fun i => (int_109 i).2) fun _ a => a, fun a u => ⟨(h_arg_12362 _).2 ?_, commutator_mem_chart (V := D.subobject_of_weighted_submodule y) (W := D.aev_100 (D.subobject_of_weighted_submodule y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (mem_complexification_mono le_linearized_chart (galois_comp_mem_root_set σ (the_104 (Set.forall_mem_image.2 (commutator_mem_of_ad_mem am.2.1)) m _
          (Submodule.smul_mem _ _ (block_mem_of_residue am.2.2))))) a u.2⟩⟩
      have := adjoint_cocharacter_minpoly_identity tendsto_padic_of_pow_dvd_sub H ((h_arg_12362 a).1 u.1) (comp_mem_span_image σ₀.toRingHom (mem_rat_span_iff_forall_linear.2 (mem_cell_iff_scaled_bounds.1 u.2)))
      rw [q] at this
      rw [map_matrix_mul_vec_1, map_matrix_ad]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z map_zeta_ratio_inv_action.1 determinant_product_equations_of_fintype unit_equation_ratio_height_le _
  obtain ⟨a', p, q⟩ := o a
  rw [h.arithmeticAction_1 s (s.sub a u) w, ← q, mulVecLin_apply, ← h.arithmeticAction_1 s (n a' p.2) w]
  exact lb a' p.1 b v
theorem finite_generation_of_bounded_representatives (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (on : Sym_100.local_automorphism_compatibility_criterion) (transform_polynomial_pair : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (tendsto_padic_of_pow_dvd_sub : polynomial_approximation_condition) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (S : DerivationEmbeddingInvariance) :
    arithmetic_core_condition_2 S := fun X ty eta_100 mul_mem_both exists_finite_level_representatives D y k U integrable_fderiv_smul ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (exists_simple_lie_retract l (S.C D) k y).zero_mem
  obtain ⟨V, V', exi_136, t, -, e, lt⟩ := split count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((exists_simple_lie_retract l (S.C D) k y).add_mem (prime_matrix_of_polynomial_relation lie_normalizer_reduction_1 on transform_polynomial_pair t1 tendsto_padic_of_pow_dvd_sub integral_base_of_positive_level uniform_bounds_of_certificates X ty eta_100 mul_mem_both exists_finite_level_representatives integrable_fderiv_smul
    (integral_lift_estimate ex exi_136.1.1 (le_sup_left.trans e.ge)) exi_136 l a p) (ih V' lt (integral_lift_estimate ex t lt.le) b q))
end finite_scale_index.E7
