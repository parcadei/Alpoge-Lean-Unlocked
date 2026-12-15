import P.BlockMatrixCommutatorEq_M17472
import P.FgAdjoinAndIsTranscendenceBasis_M72879

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
open finite_scale_index.bounded_affine_hypersurface_realization (HermitianLieRepresentation InvolutionPreservingRepresentation complex_matrix_condition_9 coefficient_bound_of_algebraic_independence weighted_derivative_sequence valuation_bound_weighted_family RationalBoxApproximation FilteredCoefficientConditions WeightedUnitaryPair Ari_100 lift_residue_array period_map_absolute_value_bound)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
open PolynomialMethods (ContainsSpecialLinear_1 IteratedIdealBounds is_dependent_over_set)
open PolynomialMethods.prime_finset_condition_6 (valuation_tuple_equivalent PlaneCurveParametrizationData intermediate_field_elimination_condition_1 is_admissible_sequence integral_polynomial_condition_21 matrix_action_bound domain_vector_condition dependent_map dependent_sum_mul_1 dependence_sub valuation_tuple_equivalent_mul_vec blm_100 contains_special_linear_iterate up height_growth_bounds_mono_2 height_growth_bounds_iff)

section
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem IndicatorDecomposition.invariant_pairing_constraint {e f : Fin r → complex_coordinate_condition n ℂ} {c : Fin r → ℂ} (t : IndicatorDecomposition L E A e f c) (cm : complex_matrix_function_condition E) (operator_relations_of_anticommutation : PairedAnticommutationRelations A ∧ 0 < r) (F : ProjectiveThetaUniformization L E e f)
    {J : complex_coordinate_condition n ℝ} {μ : InvariantTensorStabilizer → Fin r → ℤ} (h : ∀ σ i, B L (block_mem_lie_algebra_iff J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : RootCorootAxioms n}
    (s : Lie.Sub L (exists_uniform_bound_of_small_sq_integral U)) (m : ∀ σ i, S σ (e i) ∈ exists_uniform_bound_of_small_sq_integral U) (g : ∀ W, (∀ σ, ∀ x ∈ eventually_zero_of_wronskian_eq_zero L e f, S σ x ∈ W) → exists_uniform_bound_of_small_sq_integral U ≤ W) :
    ∃ P : ComplexVectorPairData L J E A U, P.Full_1 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, operator_relations_of_anticommutation, fun i => ⟨t.e0 i, fun k => ⟨t.mul_idempotent_both i k, t.matrix_coordinate_polynomial_of_nondegenerate i k⟩, t.matrix_transform_bound_mono_1 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.lie_generators_eq_smul i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => generated_lie_image_mem w.1 (fun i => ⟨w.2 σ i, by
      rw [t.lowering_eq_inv_smul_raising]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W tez_100 twm_100 σ i j => (F σ).elim
    (fun p => valuation_mixed_terms_le tez_100 twm_100 (bracket_mem (t.wronskian_locus_stable cm p (basis_vector_mem i)) (basis_vector_mem j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : PadicComplexValuation E σ (.refl ℂ)
  · rcases PadicComplexValuation.exists_rescaled_parameter_bounds cm p.symm with k | k
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).congr k]; exact t.transfer_derivation_bounds i j
    · rw [((t.mul_idempotent_both i).exists_integral_commutator_expansion (t.matrix_coordinate_polynomial_of_nondegenerate i)).conj k, show S exists_alg_equiv_of_fixed_values (S (.refl ℂ) (B L (e i) (f i))) = _ from t.valuation_of_directional_difference i, map_neg, LinearMap.neg_apply,
        t.transfer_derivation_bounds, neg_zero]
  · exact t.adjoint_commutator_estimate F p (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)) (bracket_mem (basis_vector_mem j) (coordinate_mem_generated_set j))
end

variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 h_arg_1812 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : HermitianLieRepresentation D J E h ν 𝔪 ρ) (ln : intermediate_field_elimination_condition_1 Φ) (b₀ : ContainsSpecialLinear_1 N) (c₀ : D.n ≤ N) (s₀ : ∀ k, PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem valuation_equivalent_of_weight_bounds {x : complex_coordinate_condition D.n ℂ} (a : x ∈ AffineLieMorphism E ρ) (v : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds N (ρ x)) : valuation_tuple_equivalent (Φ N) x := by
  let M : Matrix ({σ : InvariantTensorStabilizer // σ = .refl ℂ ∨ ¬ PadicComplexValuation E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [representation_entry_eq_sum, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have sum_mul_map_sub_sum : valuation_tuple_equivalent N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show is_dependent_over_set N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(mem_affine_lie_morphism_iff.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact PolynomialMethods.AckermannBounds_1.zero_is_dependent (blm_100 b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => dependent_map l.1.1.symm.toRingHom (s₀ k _ _)) sum_mul_map_sub_sum).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : InvariantTensorStabilizer, σ = .refl ℂ ∨ ¬ PadicComplexValuation E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact affine_lie_injective R (mem_affine_lie_morphism_iff.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((mem_affine_lie_morphism_iff.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem exists_full_symmetric_pair_data (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (le : h_arg_1812 ≤ 𝔪) {N₀ : ℕ} (adjoin_image_eq_top_of_base_change : PlaneCurveParametrizationData N₀ E h ν h_arg_1812) (l : N₀ ≤ N) : ∃ (V : RootCorootAxioms D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : ComplexVectorPairData D.L J E A V), P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ exists_uniform_bound_of_small_sq_integral V ↔ ∀ σ, ρ (S σ v) ∈ h_arg_1812) ∧ (∀ x ∈ AffineLieMorphism E ρ, ρ x ∈ h_arg_1812 → x ∈ exists_uniform_bound_of_small_sq_integral V) ∧
      ∀ i, valuation_tuple_equivalent (Φ N) (P.e i) ∧ valuation_tuple_equivalent (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, ⟨continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates⟩, local_valuation_bound_holds_2⟩ := adjoin_image_eq_top_of_base_change
  choose x x1 deformed_anticommutator using fun i => exists_affine_lie_preimage R (le (matrix_bound_of_auxiliary_estimates i).1)
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun i => exists_affine_lie_preimage R (le (matrix_bound_of_auxiliary_estimates i).2)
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
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.invariant_pairing_constraint cm ⟨⟨t.two, fun i j d => (((determinant_bounds_of_local_subgroups i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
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
  exact ⟨V, r, A, P, p1, g2, g1, polynomial_bound_of_joint_filtration, mv, fun u a b => invariant_period_coefficient u (analytic_tensor_entry u a b), fun i =>
    ⟨valuation_equivalent_of_weight_bounds R ln b₀ c₀ s₀ (x1 i) (deformed_anticommutator i ▸ (symmetric_shear_conjugation i).mono l), valuation_equivalent_of_weight_bounds R ln b₀ c₀ s₀ (mixed_anticommutator_eq_scaled_delta i) (y2 i ▸ fun p q => (symmetric_shear_conjugation i).mono l q p)⟩⟩
end

def AffineLieEmbedding (J : complex_coordinate_condition D.n ℝ) (V : RootCorootAxioms D.n) (H : IsHypersurfacePresentation) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - exists_positive_trace_ratio α *ᵥ H.y₀) * exists_positive_trace_ratio α = 0 ∧
  Function.Injective (com_124 α).mulVec ∧ (∀ x y, com_124 α *ᵥ B H.L x y = B D.L (com_124 α *ᵥ x) (com_124 α *ᵥ y)) ∧
    (∀ y, com_124 α *ᵥ B H.L (block_mem_lie_algebra_iff H.y₀) y = B D.L (block_mem_lie_algebra_iff J) (com_124 α *ᵥ y)) ∧ ∀ v, v ∈ exists_uniform_bound_of_small_sq_integral V ↔ ∃ x, com_124 α *ᵥ x = v
section
variable {V : RootCorootAxioms D.n} {H H' : IsHypersurfacePresentation} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem graph_coordinates_eq_of_int_matrix {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : not_mem_of_residue_relations φ = com_124 (φ.map Int.cast) ∧ graph_coordinates φ = exists_positive_trace_ratio (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem matrix_regularity_of_small_parameter {r A} (blo_104 : J ∈ homogeneous_system_of_integral_extension D.L) (P : ComplexVectorPairData D.L J E (r := r) A V) : ∃ H α, AffineLieEmbedding J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := exists_coordinates_of_subspace blo_104 P
  rw [(graph_coordinates_eq_of_int_matrix φ).1] at k
  rw [(graph_coordinates_eq_of_int_matrix φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem exi_111 (inj : Function.Injective (com_124 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => rat_matrix_map_injective (inj ((coordinate_matrix_action_1 α x).symm.trans
    ((congrArg intermediate_field_of_polynomial_hypotheses e).trans (coordinate_matrix_action_1 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem lie_hom_of_commutator (hm : ∀ x y, com_124 α *ᵥ B H.L x y = B D.L (com_124 α *ᵥ x) (com_124 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => rat_matrix_map_injective (by simp only [← mulVec_mulVec, bilinear_form_transform, coordinate_matrix_action_1 α, hm])
theorem AffineLieEmbedding.mem_adjoin_iff_exists_preimage (e : AffineLieEmbedding J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => mem_residue_set_iff.1 (root_coordinate_mem.1 ((e.2.2.2.2 _).2 ⟨intermediate_field_of_polynomial_hypotheses y, (coordinate_matrix_action_1 α y).symm.trans (congrArg intermediate_field_of_polynomial_hypotheses a)⟩)),
    fun a => mem_residue_set_iff.1 (root_coordinate_mem.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (root_coordinate_mem.2 (rational_cast_mem_real_span a))
  rw [← b]
  refine mem_cell_iff_scaled_bounds.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem AffineLieEmbedding.eventually_analytic_orbit_relation (e : AffineLieEmbedding J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.OrderedFamilyIso H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : aeval_eq_zero_iff_of_prime_relation β H'.y₀ = H.y₀) : AffineLieEmbedding J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, weierstrass_invariants_and_torsion_mem⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, com_124 (s * t) *ᵥ x = com_124 s *ᵥ com_124 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.map_rational_matrix_mul_1 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, com_124 (1 : transform_compatible a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.matrix_invariant_one (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, com_124 β *ᵥ B H'.L x y = B H.L (com_124 β *ᵥ x) (com_124 β *ᵥ y) := (Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℂ i.2.2.1).exists_integral_commutator_expansion
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← complex_coordinates_mul_vec, w, hj],
    fun x => (weierstrass_invariants_and_torsion_mem x).trans ⟨fun ⟨y, k⟩ => ⟨com_124 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [matrix_transform_mul_1, ← mulVec_mulVec, show exists_positive_trace_ratio β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem exists_subst_hom_preserving_constant (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hG : domain_vector_condition Φ G) (ln : intermediate_field_elimination_condition_1 Φ) (pj : is_admissible_sequence Φ) (exists_injective_matrix_extension : integral_polynomial_condition_21 Φ) : matrix_action_bound G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N h_arg_1812 U t ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ l adjoin_image_eq_top_of_base_change a i j definable_vector_combination
  have g := hG.1
  have b₀ := s1.1
  have blo_104 := mem_homogeneous_system_1 R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, affine_lie_morphism_of_torsion_fixed, sp⟩ := exists_full_symmetric_pair_data R ln b₀ s1.2.1.1 det_102 a2 l.cont_diff_at_smul_fderiv_apply.2.1 adjoin_image_eq_top_of_base_change le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := matrix_regularity_of_small_parameter blo_104 P
  obtain ⟨H, β, β', φ, ist_101, -, ite_102, fou_104, iterate_five_apply, t1, t2, com_109, -⟩ := exists_injective_matrix_extension D H₀ (Φ^[2] N) α₀ J ((height_growth_bounds_iff.1 s1).1.mono (up g N 0 2)) (exi_111 e₀.2.1) (lie_hom_of_commutator e₀.2.2.1)
    (e₀.mem_adjoin_iff_exists_preimage ▸ (pj D _ J E _ _ V P ((height_growth_bounds_iff.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨mul_vec_eq_zero_of_det_ne_zero.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, weierstrass_invariants_and_torsion_mem⟩ := e₀.eventually_analytic_orbit_relation ist_101 ite_102 fou_104 iterate_five_apply
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := graph_coordinates_eq_of_int_matrix φ
  rw [com_109] at shifted_commutator_sandwich_eq_zero mul_106
  generalize α₀ * β = α at *
  have exists_uniform_theta_exponent : H.y₀ ∈ prime_quotient_substitution_relations H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : HermitianLieRepresentation H H.y₀ E h ν h_arg_1812 (ρ ∘ₗ (com_124 α).mulVecLin) := ⟨⟨exists_uniform_theta_exponent, R.mem.2.1, l.cont_diff_at_smul_fderiv_apply.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (representation_bracket R _ _), fun k => mem_ring_iff_uniform_scaling R (x := com_124 α *ᵥ Pi.single k 1) (by
      rw [← transform_single_one, ← coordinate_matrix_action_1]; exact rational_vector_mem_algebra _), fun x => by have := weight_intertwine_neg R (com_124 α *ᵥ x); rwa [stabilizer_commutes_quadratic_mul_vec] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (stabilizer_commutes_quadratic_mul_vec α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((weierstrass_invariants_and_torsion_mem _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := exists_affine_lie_preimage R (l.cont_diff_at_smul_fderiv_apply.2.1 b)
      obtain ⟨x, rfl⟩ := (weierstrass_invariants_and_torsion_mem x).1 (affine_lie_morphism_of_torsion_fixed x c b)
      exact ⟨x, rfl, fun σ => (mem_affine_lie_morphism_iff.1 c σ).imp_right (congrArg ρ (stabilizer_commutes_quadratic_mul_vec α σ x)).symm.trans⟩, fun σ x => by
      have := conjugate_representation_formula R σ (com_124 α *ᵥ S σ x)
      rwa [← hj, stabilizer_commutes_quadratic_mul_vec, stabilizer_commutes_quadratic_mul_vec, action_map_binary_operation, symm_action_action] at this⟩
  have sα : IteratedIdealBounds (Φ^[3] N) α := com_109 ▸ t2.map (Int.castRingHom ℚ)
  have h_loc_11158 : ∀ k, PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (Φ^[4] N) ((ρ ∘ₗ (com_124 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (representation_entry_eq_sum (ρ := ρ) (com_124 α *ᵥ Pi.single k 1) p q).symm ▸ dependent_sum_mul_1 g (contains_special_linear_iterate g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (com_124 α) k ▸ dependent_map (Rat.castHom ℂ) (sα u k)) fun u => (det_102 u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, projection_eq_of_bracket_eq_zero, ⟨σ₀, transpose_mul_form_eq_form_mul⟩, h_mem_2556, -, h_exists_141⟩ :=
    exists_full_symmetric_pair_data R' ln (contains_special_linear_iterate g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) h_loc_11158 a2 le_rfl adjoin_image_eq_top_of_base_change (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => mem_residue_set_iff.1 (root_coordinate_mem.1 ((h_mem_2556 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := tangent_minor_cross_identity P' (φ := φ) (shifted_commutator_sandwich_eq_zero ▸ inj) (shifted_commutator_sandwich_eq_zero ▸ hm)
  rw [mul_106] at hq
  have im := adjoint_intertwining_criterion blo_104 H.mem (Φ := exists_positive_trace_ratio α) (fun x y e => block_map_injective (inj ((complex_coordinates_mul_vec α x).symm.trans ((congrArg block_mem_lie_algebra_iff e).trans (complex_coordinates_mul_vec α y)))))
    (Top.U.rectangular_matrix_condition.derivation_valuation_bound_mono ℝ (lie_hom_of_commutator hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := derivation_residue_set V) fun x =>
    ⟨fun b => ((weierstrass_invariants_and_torsion_mem _).1 (root_coordinate_mem.2 b)).elim fun w e => (logarithmic_size_estimate (x := w) (inj (by rw [← stabilizer_commutes_quadratic_mul_vec, e, scalar_action_fixes_real]))).imp fun y f =>
      block_map_injective ((complex_coordinates_mul_vec α y).trans (by rw [f, e])), fun ⟨y, e⟩ => root_coordinate_mem.1 ((weierstrass_invariants_and_torsion_mem _).2 ⟨block_mem_lie_algebra_iff y, (complex_coordinates_mul_vec α y).symm.trans (congrArg block_mem_lie_algebra_iff e)⟩)⟩
  have residue_fiber_transform := height_growth_bounds_mono_2 (hG.valuation_le_aeval_pow N 3) t1
  have affine_product_remainder_le := mul_vec_eq_zero_of_det_ne_zero.mono (hG.valuation_le_aeval_pow N 0)
  have exists_ring_maps_with_nilpotent_images : ∀ (ω : transform_compatible D.n ℚ) (ω' : transform_compatible H.n ℚ) (f : ℂ), (∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (com_124 α *ᵥ com_124 ω' *ᵥ x) = f • ρ (com_124 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => rat_matrix_map_injective (exists_polynomial_lift_2 R fun σ => by simp only [← mulVec_mulVec, coordinate_matrix_action_1, stabilizer_commutes_quadratic_mul_vec, b, c])
  have qs : ∀ {k} (q : ℚ) (x : complex_coordinate_condition k ℂ), com_124 (q • 1 : transform_compatible k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linear_maps_eq_of_agree (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (coordinate_matrix_action_1 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - aeval_eq_zero_iff_of_prime_relation α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => transpose_mul_form_eq_form_mul (funext fun k => ?_), (Top.U.coordinate_system_nonsingular P' H.mem).2⟩,
    exi_111 inj, fun x => ⟨lie_hom_of_commutator hm x, by rw [← lifted_matrix_mul_vec, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (pairing_on_bounded_subspace R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, residue_fiber_transform, PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (hG.valuation_le_aeval_pow N 3) sα,
    valuation_tuple_equivalent.mono (R := Φ (Φ^[4] N)) (hG.valuation_le_aeval_pow N 5) fun u => dependence_sub g (contains_special_linear_iterate g b₀ 4) (s2.mono (up g N 0 4) u) (valuation_tuple_equivalent_mul_vec g (contains_special_linear_iterate g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.map (Rat.castHom ℝ) sα) (height_growth_bounds_iff.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨residue_fiber_transform, H.y₀, exists_uniform_theta_exponent, E, r, A, P', R.mem.2.1, p1, p2, projection_eq_of_bracket_eq_zero, affine_product_remainder_le, fun u => (h_exists_141 u).imp (.mono (hG.valuation_le_aeval_pow N 5)) (.mono (hG.valuation_le_aeval_pow N 5))⟩, R',
    residue_fiber_transform, (height_growth_bounds_iff.1 residue_fiber_transform).2, affine_product_remainder_le, determinant_product_equations_of_pos.trans (hG.valuation_le_aeval_pow N 0), fun k => (h_loc_11158 k).mono (hG.valuation_le_aeval_pow N 4)⟩
  · refine weight_space_eq_iinf (x := S σ₀ (P'.e k)) ?_ (stabilizer_map_ne_zero ((exi_200 P').e0 k))
    rw [← con_105, show block_mem_lie_algebra_iff H.y₀ = 0 from congrArg block_mem_lie_algebra_iff b]; simp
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
