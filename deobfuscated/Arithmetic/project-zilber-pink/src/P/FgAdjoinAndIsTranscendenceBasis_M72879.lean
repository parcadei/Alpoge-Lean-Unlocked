import P.LieTargetUnique_M69195
import P.ExistsSimpleLieAlgebraRealization_M66587

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
open finite_scale_index.bounded_affine_hypersurface_realization (HermitianLieRepresentation InvolutionPreservingRepresentation complex_matrix_condition_9 coefficient_bound_of_algebraic_independence weighted_derivative_sequence valuation_bound_weighted_family RationalBoxApproximation FilteredCoefficientConditions WeightedIrreducibilityBounds WeightedUnitaryPair Ari_100 lift_residue_array period_map_absolute_value_bound parabolic_automorphism_condition)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)

section
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem van_200 (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {V : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : RootCorootAxioms n, exists_uniform_bound_of_small_sq_integral U = V := by
  classical
  have lt : ∀ {u v : complex_coordinate_condition n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, intermediate_field_of_polynomial_hypotheses w ∈ V ∧ intermediate_field_of_polynomial_hypotheses w j = 1 ∧ ∀ i, v i = 0 → intermediate_field_of_polynomial_hypotheses w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => fixed_of_rational_approximation a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : intermediate_field_of_polynomial_hypotheses q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • intermediate_field_of_polynomial_hypotheses w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem IndicatorDecomposition.lie_weight_condition_of_integral_eigenvalues {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) (operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r) (F : ProjectiveThetaUniformization L E e f)
    {J : complex_coordinate_condition n ℝ} {μ : InvariantTensorStabilizer → Fin r → ℤ} (h : ∀ σ i, B L (block_mem_lie_algebra_iff J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : RootCorootAxioms n}
    (s : Lie.Sub L (exists_uniform_bound_of_small_sq_integral U)) (m : ∀ σ i, S σ (e i) ∈ exists_uniform_bound_of_small_sq_integral U) (g : ∀ W, (∀ σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero L e f, S σ x ∈ W) → exists_uniform_bound_of_small_sq_integral U ≤ W) :
    ∃ P : ComplexVectorPairData L J E A U, P.Full_1 ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, operator_relations_of_anticommutation, fun i => ⟨t.e0 i, fun k => ⟨t.mul_idempotent_both i k, t.matrix_coordinate_polynomial_of_nondegenerate i k⟩, t.matrix_transform_bound_mono_1 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.lie_generators_eq_smul i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => generated_lie_image_mem w.1 (fun i => ⟨w.2 σ i, by
      rw [t.lowering_eq_inv_smul_raising]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W tez_100 twm_100 σ i j => (F σ).elim
    (fun p => valuation_mixed_terms_le tez_100 twm_100 (bracket_mem (t.wronskian_locus_stable cm p (basis_vector_mem i)) (basis_vector_mem j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : PadicComplexValuation E σ (.refl ℂ)
  · rcases PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm with k | k
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).congr k]; exact t.transfer_derivation_bounds i j
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).conj k, show S exists_alg_equiv_of_fixed_values (S (.refl ℂ) (B L (e i) (f i))) = _ from t.valuation_of_directional_difference i, map_neg, LinearMap.neg_apply,
        t.transfer_derivation_bounds, neg_zero]
  · exact t.adjoint_commutator_estimate F p (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) (bracket_mem (basis_vector_mem j) (coordinate_mem_generated_set j))
end

variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 h_arg_1812 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {U : Finset ι} {t : transform_compatible D.n ℚ} (R : HermitianLieRepresentation D J E h ν 𝔪 ρ) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws)
  (l : Ari_100 E h ν 𝔪 h_arg_1812 U)
include R a2 l
theorem exists_symmetric_root_data : ∃ (V : RootCorootAxioms D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : ComplexVectorPairData D.L J E A V), P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ exists_uniform_bound_of_small_sq_integral V ↔ ∀ σ, ρ (S σ v) ∈ h_arg_1812) ∧ ∀ x ∈ AffineLieMorphism E ρ, ρ x ∈ h_arg_1812 → x ∈ exists_uniform_bound_of_small_sq_integral V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, ⟨continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates⟩, local_valuation_bound_holds_2⟩ := l.gen
  choose x x1 deformed_anticommutator using fun i => exists_affine_lie_preimage R (l.cont_diff_at_smul_fderiv_apply.2.1 (matrix_bound_of_auxiliary_estimates i).1)
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun i => exists_affine_lie_preimage R (l.cont_diff_at_smul_fderiv_apply.2.1 (matrix_bound_of_auxiliary_estimates i).2)
  have t : IndicatorDecomposition D.L E A x y c := ⟨fun i => (determinant_bounds_of_local_subgroups i).1, fun i z => (determinant_bounds_of_local_subgroups i).2.1 (by rw [← deformed_anticommutator, z, map_zero]),
    fun i => generated_function_of_affine_lie R a2 (x1 i) (by rw [deformed_anticommutator]; exact (determinant_bounds_of_local_subgroups i).2.2.1), fun i => generated_function_of_affine_lie R a2 (mixed_anticommutator_eq_scaled_delta i) (by rw [y2]; exact fun p q => (determinant_bounds_of_local_subgroups i).2.2.1 q p),
    fun i => affine_lie_injective R (action_mem_affine_lie valuation_refl (x1 i)) (Submodule.smul_mem _ _ (mixed_anticommutator_eq_scaled_delta i)) (representation_twist_eq R (by
      rw [map_smul, deformed_anticommutator, y2, mul_smul_comm]; exact (determinant_bounds_of_local_subgroups i).2.2.2.1)),
    fun i j => affine_lie_injective R (bracket_mem_affine_lie_morphism R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [representation_bracket R, representation_bracket R, map_smul, deformed_anticommutator, deformed_anticommutator, y2, Int.cast_smul_eq_zsmul]; exact ((determinant_bounds_of_local_subgroups i).2.2.2.2.2 j).2),
    fun i j d => affine_lie_injective R (bracket_mem_affine_lie_morphism R _ (mixed_anticommutator_eq_scaled_delta j)) (zero_mem _) (by rw [representation_bracket R, deformed_anticommutator, y2, (((determinant_bounds_of_local_subgroups i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ PadicComplexValuation E σ (.refl ℂ) → ∀ u ∈ AffineLieMorphism E ρ, ∀ v ∈ AffineLieMorphism E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    affine_lie_injective R (bracket_mem_affine_lie_morphism R _ b) (zero_mem _) (by rw [representation_bracket R, (mem_affine_lie_morphism_iff.1 a σ).resolve_left p]; simp)
  have exists_subst_hom_preserving_constant : Lie.Sub D.L (h_arg_1812.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [exists_integral_commutator_expansion, R.lie]; exact continuous_polynomial_of_lie_reduction _ a _ b)
  have tez_100 : eventually_zero_of_wronskian_eq_zero D.L x y ≤ AffineLieMorphism E ρ := valuation_mixed_terms_le (fun u _ v b => bracket_mem_affine_lie_morphism R u b) fun i => ⟨x1 i, mixed_anticommutator_eq_scaled_delta i⟩
  have twm_100 : eventually_zero_of_wronskian_eq_zero D.L x y ≤ h_arg_1812.comap ρ := valuation_mixed_terms_le exists_subst_hom_preserving_constant fun i => ⟨Submodule.mem_comap.2 (by rw [deformed_anticommutator]; exact (matrix_bound_of_auxiliary_estimates i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (matrix_bound_of_auxiliary_estimates i).2)⟩
  have analytic_tensor_entry : ∀ u ∈ AffineLieMorphism E ρ, ρ u ∈ h_arg_1812 → u ∈ eventually_zero_of_wronskian_eq_zero D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := local_valuation_bound_holds_2 (a := (eventually_zero_of_wronskian_eq_zero D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, bracket_mem a b, representation_bracket R u v⟩, fun i => ⟨⟨_, basis_vector_mem i, deformed_anticommutator i⟩, _, coordinate_mem_generated_set i, y2 i⟩⟩ b
    rwa [← affine_lie_injective R (tez_100 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : InvariantTensorStabilizer, (h_arg_1812.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_arg_1812 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := van_200 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have invariant_period_coefficient : ∀ u ∈ eventually_zero_of_wronskian_eq_zero D.L x y, u ∈ exists_uniform_bound_of_small_sq_integral V := fun u a => (mv u).2 fun σ => (mem_affine_lie_morphism_iff.1 (tez_100 a) σ).elim (fun p => twm_100 (t.wronskian_locus_stable cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.lie_weight_condition_of_integral_eigenvalues cm ⟨⟨t.two, fun i j d => (((determinant_bounds_of_local_subgroups i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, level_subgroup_of_matrix_and_polynomial⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (mixed_anticommutator_eq_scaled_delta j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← action_symm_cancel σ (block_mem_lie_algebra_iff J), ← action_map_binary_operation, affine_lie_injective R (bracket_mem_affine_lie_morphism R (S σ.symm (block_mem_lie_algebra_iff J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.con_105 σ _).trans (by
        rw [map_smul, deformed_anticommutator, (determinant_bounds_of_local_subgroups i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), map_smul_semilinear, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => lie_sub_comap exists_subst_hom_preserving_constant σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => stabilizer_maps_root_space σ _ (invariant_period_coefficient _ (basis_vector_mem i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := representation_action_sum R
      choose u u1 mem_subfield_of_algebraic_sequence using fun σ : InvariantTensorStabilizer => exists_affine_lie_preimage R (R.ran (S σ.symm v))
      rw [exists_polynomial_lift_2 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (analytic_tensor_entry _ (u1 σ) (by rw [mem_subfield_of_algebraic_sequence]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := representation_twist_eq_zero R p (x := S σ.symm v - u σ) (by rw [map_sub, mem_subfield_of_algebraic_sequence, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← reindex_reindex_1 τ σ, action_symm_cancel] at this
  exact ⟨V, r, A, P, p1, g2, g1, polynomial_bound_of_joint_filtration, mv, fun u a b => invariant_period_coefficient u (analytic_tensor_entry u a b)⟩
omit a2 in
theorem pairing_on_bounded_subspace (a : period_map_absolute_value_bound ρ (valuation_bound_weighted_family U) t) (i : D.OrderedFamilyIso D t) (j : aeval_eq_zero_iff_of_prime_relation t J = J) {V : RootCorootAxioms D.n} (mv : ∀ v, v ∈ exists_uniform_bound_of_small_sq_integral V ↔ ∀ σ, ρ (S σ v) ∈ h_arg_1812)
    (s : Lie.Sub D.L (exists_uniform_bound_of_small_sq_integral V)) (off_diagonal_entry_eq_zero : ∀ v ∈ exists_uniform_bound_of_small_sq_integral V, B D.L (block_mem_lie_algebra_iff J) v ∈ exists_uniform_bound_of_small_sq_integral V) : {x ∈ prime_quotient_substitution_relations D.L J | x - J ∈ derivation_residue_set V} = W.ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over t) := by
  have blo_104 := mem_homogeneous_system_1 R.mem.1
  have hb : SurjectiveParabolicLieEndomorphism D.L (bifiltration_and_deriv_compatibility_of_over t) := Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℝ i.2.2.1
  replace j : bifiltration_and_deriv_compatibility_of_over t *ᵥ J = J := j
  rw [W.ThetaLevelHypotheses, ← orbit_eq_of_mem R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (block_map_injective ((complex_coordinates_mul_vec t _).trans (exists_polynomial_lift_2 R fun σ => ?_)))
    rw [stabilizer_commutes_quadratic_mul_vec, ← mul_one (ρ _), ← l.transformed_chart_value.inv.1, ← mul_assoc, a, commute_involution_iff.2 (l.cont_diff_at_smul_fderiv_apply.2.2 _ ((mv _).1 (root_coordinate_mem.2 c) σ)), mul_assoc, l.transformed_chart_value.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (map_mem_valuation_subring_iff blo_104).1.le b
  have e : bifiltration_and_deriv_compatibility_of_over t *ᵥ v = v := (normalized_sub_mem_iff blo_104 d (U := LinearMap.eqLocus (bifiltration_and_deriv_compatibility_of_over t).mulVecLin .id) (fun u (f : bifiltration_and_deriv_compatibility_of_over t *ᵥ u = u) w
    (g : bifiltration_and_deriv_compatibility_of_over t *ᵥ w = w) => (hb.exists_integral_commutator_expansion u w).trans (by rw [f, g]; rfl)) fun w (g : bifiltration_and_deriv_compatibility_of_over t *ᵥ w = w) => (hb.exists_integral_commutator_expansion J w).trans
    (by rw [j, g]; rfl)).1 (show bifiltration_and_deriv_compatibility_of_over t *ᵥ (normalized_coordinate_ratio D.L J v - J) = normalized_coordinate_ratio D.L J v - J by rw [mulVec_sub, c, j])
  refine (normalized_sub_mem_iff blo_104 d (fun u f w g => root_coordinate_mem.1 (by rw [exists_integral_commutator_expansion, coordinates_ad_mul_vec]; exact s _ (root_coordinate_mem.2 f) _ (root_coordinate_mem.2 g))) fun w g =>
    root_coordinate_mem.1 (by rw [coordinates_ad_mul_vec]; exact off_diagonal_entry_eq_zero _ (root_coordinate_mem.2 g))).2 (root_coordinate_mem.1 ((mv _).2 fun σ =>
      l.norm_kronecker_eq_mul σ.symm _ (R.ran _) (subset_polynomial_of_tensor_action R d.1 σ.symm) (commute_involution_iff.1 ?_)))
  rw [← a, ← stabilizer_commutes_quadratic_mul_vec, ← complex_coordinates_mul_vec, show aeval_eq_zero_iff_of_prime_relation t v = v from e]
omit R l
theorem fg_adjoin_and_is_transcendence_basis : parabolic_automorphism_condition := fun D J E ι _ _ h ν 𝔪 ρ R h_arg_1812 U t l a i j definable_vector_combination => by
  have blo_104 := mem_homogeneous_system_1 R.mem.1
  obtain ⟨V, r, A, P, p1, p2, projection_eq_of_bracket_eq_zero, ⟨σ₀, transpose_mul_form_eq_form_mul⟩, mv, affine_lie_morphism_of_torsion_fixed⟩ := exists_symmetric_root_data R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, weierstrass_invariants_and_torsion_mem⟩ := exists_coordinates_of_subspace blo_104 P
  obtain ⟨α, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, not_mem_of_residue_relations φ = com_124 α ∧ graph_coordinates φ = exists_positive_trace_ratio α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [shifted_commutator_sandwich_eq_zero] at inj hm hj weierstrass_invariants_and_torsion_mem
  rw [mul_106] at z im hq
  have exists_uniform_theta_exponent : J' ∈ prime_quotient_substitution_relations L' J' := mem_connectedComponentIn h'
  have R' : HermitianLieRepresentation ⟨m, L', J', h'⟩ J' E h ν h_arg_1812 (ρ ∘ₗ (com_124 α).mulVecLin) := ⟨⟨exists_uniform_theta_exponent, R.mem.2.1, l.cont_diff_at_smul_fderiv_apply.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (representation_bracket R _ _), fun k => mem_ring_iff_uniform_scaling R (x := com_124 α *ᵥ Pi.single k 1) (by
      rw [← transform_single_one, ← coordinate_matrix_action_1]; exact rational_vector_mem_algebra _), fun x => by have := weight_intertwine_neg R (com_124 α *ᵥ x); rwa [stabilizer_commutes_quadratic_mul_vec] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (stabilizer_commutes_quadratic_mul_vec α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((weierstrass_invariants_and_torsion_mem _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := exists_affine_lie_preimage R (l.cont_diff_at_smul_fderiv_apply.2.1 b)
      obtain ⟨x, rfl⟩ := (weierstrass_invariants_and_torsion_mem x).1 (affine_lie_morphism_of_torsion_fixed x c b)
      exact ⟨x, rfl, fun σ => (mem_affine_lie_morphism_iff.1 c σ).imp_right (congrArg ρ (stabilizer_commutes_quadratic_mul_vec α σ x)).symm.trans⟩, fun σ x => by
      have := conjugate_representation_formula R σ (com_124 α *ᵥ S σ x)
      rwa [← hj, stabilizer_commutes_quadratic_mul_vec, stabilizer_commutes_quadratic_mul_vec, action_map_binary_operation, symm_action_action] at this⟩
  have exists_ring_maps_with_nilpotent_images : ∀ (ω : transform_compatible D.n ℚ) (ω' : transform_compatible m ℚ) (f : ℂ), (∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (com_124 α *ᵥ com_124 ω' *ᵥ x) = f • ρ (com_124 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => rat_matrix_map_injective (exists_polynomial_lift_2 R fun σ => by simp only [← mulVec_mulVec, coordinate_matrix_action_1, stabilizer_commutes_quadratic_mul_vec, b, c])
  have qs : ∀ {k} (q : ℚ) (x : complex_coordinate_condition k ℂ), com_124 (q • 1 : transform_compatible k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linear_maps_eq_of_agree (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (coordinate_matrix_action_1 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - aeval_eq_zero_iff_of_prime_relation α J', J', ⟨⟨⟨fun (b : J' = 0) => transpose_mul_form_eq_form_mul (funext fun k => ?_), (Top.U.coordinate_system_nonsingular P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => rat_matrix_map_injective (inj ((coordinate_matrix_action_1 α x).symm.trans
      ((congrArg intermediate_field_of_polynomial_hypotheses e).trans (coordinate_matrix_action_1 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => rat_matrix_map_injective (by
        simp only [← mulVec_mulVec, bilinear_form_transform, coordinate_matrix_action_1 α, hm]), by rw [← lifted_matrix_mul_vec, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (pairing_on_bounded_subspace R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', exists_uniform_theta_exponent, E, r, A, P', R.mem.2.1, e2 p1, p2, projection_eq_of_bracket_eq_zero⟩, R'⟩
  · refine weight_space_eq_iinf (x := S σ₀ (P'.e k)) ?_ (stabilizer_map_ne_zero ((exi_200 P').e0 k))
    rw [← e1, ← con_105, show block_mem_lie_algebra_iff J' = 0 from congrArg block_mem_lie_algebra_iff b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (weierstrass_invariants_and_torsion_mem v).1 b
    exact (weierstrass_invariants_and_torsion_mem _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := exists_self_adjoint_scalar_action R b
    exact (smul_mem_sum_bound R' a2 c d).imp fun ω' g => ⟨g.1, exists_ring_maps_with_nilpotent_images ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := exists_self_adjoint_scalar_action R' b
    exact (smul_mem_sum_bound R a2 c d).imp fun ω' g => ⟨g.1, exists_ring_maps_with_nilpotent_images ω' ω f g.2 e⟩
  · simpa [mul_apply, scaled_mul_mem_filtration, exists_positive_trace_ratio, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := definable_vector_combination
    obtain ⟨f, c, d, e⟩ := exists_self_adjoint_scalar_action R b
    obtain ⟨v, wed_100⟩ := exists_image_ne_zero R'
    refine (smul_mem_sum_bound R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => rat_matrix_map_injective (exists_polynomial_lift_2 R fun σ => ?_))⟩
    have := g.2 (intermediate_field_of_polynomial_hypotheses v)
    rw [u, qs, map_smul] at this
    rw [coordinate_matrix_action_1, coordinate_matrix_action_1, stabilizer_commutes_quadratic_mul_vec, stabilizer_commutes_quadratic_mul_vec, e, qs, map_smul, smul_left_injective ℂ wed_100 this]

end finite_scale_index.LT.A
