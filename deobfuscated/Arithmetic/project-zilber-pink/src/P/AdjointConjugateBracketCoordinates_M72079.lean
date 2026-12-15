import P.AlgebraicIndependentOfAdjoinEqTop_M98444

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.PolynomialSubstitution_15
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S PeriodDomainRepresentation
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery matrix_translation_half_bound exists_action_period_matrix_bound upper_half_plane_action_laws spe_100 exists_nonzero_twisted_power_sum)
variable {n g r k : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ x y s s' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

section
variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include weighted_projectors_mul_inverse h₀
theorem exists_invertible_basis_change {F F' : DifferentialGeneratingSystem D μ₀} (f : IntegralDifferentialBasis D μ₀ μ F) (f' : IntegralDifferentialBasis D μ₀ μ F') :
    ∃ u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : DifferentialGeneratingSystem D μ₀}, IntegralDifferentialBasis D μ₀ μ F → IntegralDifferentialBasis D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := representation_mul_inv (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (matrix_ext_of_eval_eq fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, transpose_kernel_iff_mem_ad_range weighted_projectors_mul_inverse h₀ f',
      ← transpose_kernel_iff_mem_ad_range weighted_projectors_mul_inverse h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem exists_profile_system (h : μ ∈ prime_quotient_substitution_relations D μ₀) : ∃ F, IntegralDifferentialBasis D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = mollify_support_and_fderiv D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := exi_111 weighted_projectors_mul_inverse h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem exists_lifted_field_basis_1 (analytic_index_list_1 : upper_half_plane_action_laws) (hc : Lie.bounded_convex_lie_chart_laws) (canonical_height_criterion : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (h : μ ∈ prime_quotient_substitution_relations D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) (MvPolynomial (is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) ℂ),
      IntegralDifferentialBasis D μ₀ μ (L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ μ))) :) ∧ ∀ ν ∈ prime_quotient_substitution_relations D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ ν))) = -L.map (MvPolynomial.eval (smooth_transition_chain_rule (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := canonical_height_criterion B.D
  obtain ⟨F, f⟩ := exists_profile_system weighted_projectors_mul_inverse h₀ h
  let T := fun c : is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : WittCoordinateLift (g + r))
  let N := fun c : is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α)
    (of fun (p : is_admissible_matrix.double_block_equiv (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (smooth_transition_chain_rule (e.σ ν)) *ᵥ x = Sum.elim (((RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ ν).2)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ prime_quotient_substitution_relations D μ₀, N (smooth_transition_chain_rule (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => matrix_ext_of_eval_eq fun z => by
    have : (RationalBoxApproximation.projection_inverse_identities B.D B₀ (e.σ ν).2)ᵀ * scaled_mul_mem_filtration B.D.L ℂ * minpoly_eq_of_monic_irreducible ℂ e.α * (ad D.L ℂ ν + 1) = 0 := filtration_product_ad_add_one_eq_zero e m (fr _ (sigma_mem_and_identities e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, eval_ad_add_one_eq_zero e analytic_index_list_1 m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := factorial_mem_prime_of_log_norm_bound (toLin' (of F)ᵀ) (toLin' (N (smooth_transition_chain_rule (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e analytic_index_list_1 h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [exp_continuous_at_zero_and_local_left_inv e (eval_eq_zero_of_neg_eigenvector e analytic_index_list_1 h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (mul_vec_eq_zero_of_product_eq_zero e h (fr _ (sigma_mem_and_identities e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (transpose_kernel_iff_mem_ad_range weighted_projectors_mul_inverse h₀ f).2 ⟨w, rfl⟩
  have pa : theta_conjugation_relation fun c : is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (theta_conjugation_relation.polynomial_expression_bound_map_of_monomials (matrix_to_derivation_polynomial B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (ad_eq_structure_matrix _).symm
  have valuation_bound_polynomial_eval : theta_conjugation_relation fun c : is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((theta_conjugation_relation.k 1).add pa).add ((theta_conjugation_relation.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [IsHypersurfacePresentation.e2, smul_one_mul, pow_two]
  have local_property_of_uniform_presentations : theta_conjugation_relation fun c => derivation_to_triples (T c) := .exists_uniform_residue_bound (by
    rintro i (j | j)
    exacts [⟨.C ((1 : WittCoordinateLift _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [derivation_to_triples, T]⟩])
  have exists_bounded_power_majorant : theta_conjugation_relation fun c => stacked_period_matrix (T c) := .exists_uniform_residue_bound (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : WittCoordinateLift _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have residue_comparison_coordinate_transform : theta_conjugation_relation N := .exists_uniform_residue_bound (by
    rintro (i | p) a
    exacts [(((valuation_bound_polynomial_eval.mul (.k (of B₀))).trdeg_of_independent_coordinate_polynomials.mul (.k (scaled_mul_mem_filtration B.D.L ℂ))).mul (.k (minpoly_eq_of_monic_irreducible ℂ e.α))).exists_polynomial_entry i a,
      ((local_property_of_uniform_presentations.mul (.k (eval_comp_const e (Pi.single a 1)))).mul exists_bounded_power_majorant).exists_polynomial_entry p.1 p.2])
  obtain ⟨L, hL⟩ := ((theta_conjugation_relation.k (LinearMap.toMatrix' k)).mul residue_comparison_coordinate_transform).trdeg_of_independent_coordinate_polynomials
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (smooth_transition_chain_rule (e.σ μ)) := matrix_ext_of_eval_eq fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem exists_uniform_lattice_bound_1 {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (exists_nonzero_twisted_power_sum m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (exists_nonzero_twisted_power_sum m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (exists_nonzero_twisted_power_sum m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem exists_real_imaginary_decomposition (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [mem_weight_space_iff, ← map_weight_matrix ofRealHom] at h
  refine ⟨mem_weight_space_iff.2 (funext fun i => ?_), mem_weight_space_iff.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem exists_cartan_fixed_pointwise {a : transform_compatible n ℝ} (h : real_matrix_condition D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [fixed_real_and_imag s, mulVec_add, mulVec_smul, ← complexify_mul_vec_1, ← complexify_mul_vec_1, h.2.2.1 _ (exists_real_imaginary_decomposition m).1, h.2.2.1 _ (exists_real_imaginary_decomposition m).2]
theorem map_of_real_one_add_ad (t : complex_coordinate_condition n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (block_mem_lie_algebra_iff t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, ad_complexification]
theorem real_matrix_one_add_ad (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {t : complex_coordinate_condition n ℝ} (m : t ∈ G D ℝ 2) : real_matrix_condition D μ₀ (1 + ad D.L ℝ t) := by
  have c : block_mem_lie_algebra_iff t ∈ G D ℂ 2 := map_mem_generated_group ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (one_add_ad_automorphism m).2).ne_zero, (one_add_ad_automorphism m).1, fun s q => by
    rw [add_mulVec, one_mulVec, ad_mul_vec_eq_zero_of_grade_two m q, add_zero], ?_⟩
  rw [map_of_real_one_add_ad]
  exact (Set.image_subset_iff.2 fun μ q => ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(one_add_ad_automorphism c).2, one_mulVec])⟩
theorem star_real_lift {m : ℕ} (t : complex_coordinate_condition m ℝ) : star (block_mem_lie_algebra_iff t) = block_mem_lie_algebra_iff t := funext fun _ => conj_ofReal _
section
variable (FreeGradedGenerators : block_coordinate_linearity_and_recovery) (analytic_index_list_1 : upper_half_plane_action_laws) (l1 : SiegelGeometry.coefficientNorm_1)
include FreeGradedGenerators analytic_index_list_1 l1
theorem adjoint_conjugate_bracket_coordinates (h : μ ∈ prime_quotient_substitution_relations D μ₀) : eval_comp_const e (ad D.L ℂ μ *ᵥ star μ) = bounded_aeval_of_common_denominator 0 0 0 ((2 * I) • exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [map_ad_action, show minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ star μ = star (minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ μ) by ext; simp [minpoly_eq_of_monic_irreducible, mulVec, dotProduct], (sigma_mem_and_identities e h).2.2.1, star_smul,
      star_real_lift, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((coordinates_of_weight_operator e FreeGradedGenerators span_products_eq_prod_span b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, scale_common_denominator _ _ _ _ FreeGradedGenerators]; simp
  · rw [W, map_ad_action, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • eval_comp_const e (star μ) = (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(sigma_mem_and_identities e h).2.2.2]; ext; simp [eval_comp_const, Fintype.linearCombination_apply, Matrix.sum_apply, is_admissible_matrix.toC, map_ofNat]
  refine smul_right_injective _ two_mul_I_ne_zero (smul_right_injective _ (neg_ne_zero.2 two_mul_I_ne_zero) ?_)
  have p := specialization_lift_identity e l1 h
  have q := (analytic_index_list_1 g r _ (sigma_mem_and_identities e h).1).2.2.1
  beta_reduce
  rw [← adjoint_coordinate_identity e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, scale_common_denominator _ _ _ _ FreeGradedGenerators, scale_common_denominator _ _ _ _ FreeGradedGenerators]
  generalize (e.σ μ).1 = T at *
  have q' : (is_admissible_matrix.transfer_invariant_valuation_predicate T).map (starRingEnd ℂ) = bounded_aeval_of_common_denominator (-I) (exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting T))) (-I • exists_nonzero_twisted_power_sum (is_admissible_matrix.elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting T) * is_admissible_matrix.elliptic_quotient_parameter T))
      (-(2 * I) • (is_admissible_matrix.is_semisimple_ad_of_commuting T - (2 * I) • exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting T).map im)) - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (is_admissible_matrix.elliptic_quotient_parameter T) (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting T) * is_admissible_matrix.elliptic_quotient_parameter T))) := by
    rw [q, map_block_construction_1, conj_I]
    congr 1 <;> ext i j <;> simp [exists_nonzero_twisted_power_sum, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (is_admissible_matrix.is_semisimple_ad_of_commuting T i j)
  rw [q', q, ((FreeGradedGenerators g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show exists_nonzero_twisted_power_sum (bilinear_operation_bound _ _) = bilinear_operation_bound (exists_nonzero_twisted_power_sum _) (exists_nonzero_twisted_power_sum _) from bilinear_map_base_change ofRealHom _ _,
    show exists_nonzero_twisted_power_sum (SiegelGeometry.complex_of_rooted_direction_system (is_admissible_matrix.local_component_lifting T) * is_admissible_matrix.elliptic_quotient_parameter T) = exists_nonzero_twisted_power_sum _ * exists_nonzero_twisted_power_sum _ from of_real_matrix_mul_2 _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [bilinear_operation_bound, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem exists_real_matrix_and_group_element (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) : ∃ (l : upper_half_plane_relation (g + r) ℂ × complex_coordinate_condition B.D.n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ) (C : ℝ), ∀ μ ∈ prime_quotient_substitution_relations D μ₀,
    μ = l (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ μ).1, block_mem_lie_algebra_iff (e.σ μ).2) ∧ ∃ a t, real_matrix_condition D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • block_mem_lie_algebra_iff t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1 i j).im|) ∧ ∀ F, IntegralDifferentialBasis D μ₀ μ₀ F → IntegralDifferentialBasis D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IntegralDifferentialBasis D μ₀ μ ((1 + ad D.L ℂ (-(I • block_mem_lie_algebra_iff t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • eval_comp_const e) (I • (minpoly_eq_of_monic_irreducible ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => exp_continuous_at_zero_and_local_left_inv e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left two_mul_I_ne_zero)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • eval_comp_const e x, I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : IteratedIdealBounds r ℂ →ₗ[ℂ] upper_half_plane_relation (g + r) ℂ :=
    { toFun S := bounded_aeval_of_common_denominator 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [common_denominator_add _ _ _ _ FreeGradedGenerators]
      map_smul' t _ := by simp [scale_common_denominator _ _ _ _ FreeGradedGenerators, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := exists_uniform_lattice_bound_1 Λ
  have m₀ : μ₀ ∈ prime_quotient_substitution_relations D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ prime_quotient_substitution_relations D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap, valuation_le_of_power_ratio_mem e analytic_index_list_1 m FreeGradedGenerators l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(sigma_mem_and_identities e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, real_matrix_condition D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • block_mem_lie_algebra_iff t := by
    obtain ⟨a, s, p, q, o⟩ := ((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((weighted_projectors_mul_inverse n D μ₀ h₀).1 _ _ (real_matrix_one_add_ad weighted_projectors_mul_inverse h₀ (exists_real_imaginary_decomposition q).1) p).1, (exists_real_imaginary_decomposition q).2, ?_⟩
    rw [of_real_matrix_mul_2, map_of_real_one_add_ad, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (block_mem_lie_algebra_iff _) (map_mem_generated_group ofRealHom (exists_real_imaginary_decomposition q).1), add_assoc, ← fixed_real_and_imag, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, exists_cartan_fixed_pointwise p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ prime_quotient_substitution_relations D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : block_mem_lie_algebra_iff t ∈ G D ℂ 2 := map_mem_generated_group ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨lifted_field_basis_transform_1 (complexified_lie_automorphism_and_inverse p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact lifted_field_basis_transform_1 (one_add_ad_automorphism (Submodule.smul_mem _ I c)) (lifted_field_basis_transform_1 (complexified_lie_automorphism_and_inverse p) f m) h
  have z : (2 * I) • block_mem_lie_algebra_iff t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := valuation_le_of_power_ratio_mem e analytic_index_list_1 m FreeGradedGenerators l1 c
    rw [← exists_cartan_fixed_pointwise p (adjoint_conjugate_bracket_coordinates e FreeGradedGenerators analytic_index_list_1 l1 m₀).2, (complexified_lie_automorphism_and_inverse p).1.exists_integral_commutator_expansion, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (block_mem_lie_algebra_iff t) *ᵥ star ν = block_mem_lie_algebra_iff t := by
      rw [show ad D.L ℂ (block_mem_lie_algebra_iff t) *ᵥ star ν = star (ad D.L ℂ (block_mem_lie_algebra_iff t) *ᵥ ν) by rw [ad_complexification]; ext; simp [mulVec, dotProduct], ad_mul_vec_eq_neg_swap, b,
        neg_neg, star_real_lift]
    simp only [star_add, star_smul, star_real_lift, ad_add_3, ad_smul_of_comm_ring, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', ad_mul_vec_self_1,
      star_def, conj_I]
    module
  have w : block_mem_lie_algebra_iff t = Λ (exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1).map im)) - Λ (exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ₀).1).map im)) := by
    rw [← hl (block_mem_lie_algebra_iff t), mul_vec_eq_zero_of_mem_succ e c, smul_zero, ← map_smul, z, map_sub, (adjoint_conjugate_bracket_coordinates e FreeGradedGenerators analytic_index_list_1 l1 h).1, (adjoint_conjugate_bracket_coordinates e FreeGradedGenerators analytic_index_list_1 l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖block_mem_lie_algebra_iff t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (block_mem_lie_algebra_iff t) i)
  have evr_100 := hK ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1).map im)
  have blm_100 : 0 ≤ ∑ i, ∑ j, |(is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at evr_100
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (exists_nonzero_twisted_power_sum ((is_admissible_matrix.is_semisimple_ad_of_commuting (e.σ μ₀).1).map im)))) blm_100]
end
end ArithmeticMatrix.PolynomialSubstitution_15
