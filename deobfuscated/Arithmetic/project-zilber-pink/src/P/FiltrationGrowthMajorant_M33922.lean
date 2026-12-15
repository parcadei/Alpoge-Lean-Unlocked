import P.LieRepresentationOfAdjointGeneration_M58933
import P.QuasiperiodicLiftOfEmbeddingData_M76520

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization.S
open Matrix Complex finite_scale_index.L finite_scale_index.LT.M
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open Top.U (exists_homogeneous_polynomial_over_algebra minpoly_eq_of_monic_irreducible)
open PolynomialMethods.prime_finset_condition_6 (domain_vector_condition intermediate_field_elimination_condition_1 prime_power_window_extension_condition is_admissible_sequence finite_matrix_bound diagonal_exponent_le_add_one definable_vector_combination contains_special_linear_iterate up blm_100 eq_one_iff_eventually_eq_one dependent_map dependent_of_injective_map is_dependent_over_set_mul dependence_sub dependent_neg product_dependence_bound dependent_sum_mul_1 weighted_bounds_mul weighted_bound_sum weighted_irreducibility_of_even_height height_growth_bounds_iff height_growth_bounds_mono_2)
open PolynomialMethods.prime_finset_condition_6.CoordinateMatrix
open PolynomialMethods.AckermannBounds_1 (is_dependent_over_set_mono_1 zero_is_dependent exists_int_eq_coordinate dependent_inv closed_projective_embedding_mono)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : BoundedLieFiltration} {𝔉 𝔊 : ℕ → ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem exists_hermitian_lie_representation_1 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.ComplexVectorPairData D.L J E A ⊤) {ϖ s col} (blo_104 : J ∈ D.X) (cm : Lie.complex_matrix_function_condition E) (transform_polynomial_pair : P.Full_1)
    (w : PositiveCartanMatrix A ϖ s col) : ∃ ρ, HermitianLieRepresentation D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (local_number_field_estimate A ϖ s col Finset.univ) ρ ∧
      ((∀ i, ρ (P.e i) = AffineLieEmbedding s i ∧ ρ (P.f i) = (AffineLieEmbedding s i)ᵀ) ∧ ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) ∧
      (∀ σ, ∃ q : ℚ, exi_101 ρ σ (block_mem_lie_algebra_iff J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (exi_101 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * exi_101 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (PadicComplexValuation E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ blo_104
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.integral_system_member_spec D.L ℂ pt
  have d := det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1
  have r' := affine_embedding_transpose_correspondence w.two w.neg w.cusp_norm_bounds w.norm_sq_mul_pow_le_sum_of_squares
  have top := ModularBranchData.top P pt cm
  obtain ⟨sf, partial_derivative_relations⟩ : _ ∧ Bou_100 (L := G D.L) A P.e P.f := ModularBranchData.partial_derivative_relations P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', h_arg_6901, val', z'⟩ := partial_derivative_relations.correspondence_of_adjoint_family d w.two ne r' affine_embedding_adjoint_eq_transpose top
  have commute_ad : ∀ i, complex_vector_action A ϖ s col (Pi.single i 1) = AffineLieEmbedding s i := fun i => Matrix.ext w.coordinate_action_single_entry
  have sk := ad_kernel_stable (conjugate_linear_map D.L) iterated_ratio_analytic_criterion ring_map_involutive (fun i => (P.mem i).2.2) top h_arg_6901 val' z' sf
  have exists_bounded_integer_kernel_generators := fun x => local_bound_matrix_image (x := x) top h_arg_6901 val' partial_derivative_relations r' d w.two ne fun i => commute_ad i ▸ w.single_coordinate_action_ne_zero i
  have dq := fun σ : InvariantTensorStabilizer => exists_rational_shift_diagonal (L := G D.L) (x := σ.symm ∘ block_mem_lie_algebra_iff J) h_arg_6901 val' z' partial_derivative_relations d (lie_bracket_transpose_eq_diagonal w.two w.cusp_norm_bounds w.norm_sq_mul_pow_le_sum_of_squares) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(ad_eigenvector_aut_symm (P.con_105 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (ad_eigenvector_aut_symm (ModularBranchData.weighted_product_bound P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have valuation_subring_coordinate_criterion : ∀ σ : InvariantTensorStabilizer, PadicComplexValuation E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (transform_polynomial_pair σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (ModularBranchData.matrix_transform_bound_mono_1 P cm σ i).symm).trans (z' _ (standard_part_mem (conjugate_linear_map D.L) iterated_ratio_analytic_criterion
      ring_map_involutive (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((ModularBranchData.partial_derivative_relations P cm σ).1 i).1⟩
  have l := w.exists_local_analytic_factorization (I := Finset.univ)
  have ran := all top ((local_number_field_estimate A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := h_arg_6901
  have val : ∀ i, ρ (P.e i) = AffineLieEmbedding s i ∧ ρ (P.f i) = (AffineLieEmbedding s i)ᵀ := val'
  replace valuation_subring_coordinate_criterion : ∀ σ : InvariantTensorStabilizer, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := valuation_subring_coordinate_criterion
  replace dq : ∀ σ : InvariantTensorStabilizer, ∃ q : ℚ, ρ (σ.symm ∘ block_mem_lie_algebra_iff J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ local_number_field_estimate A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ local_number_field_estimate A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← commute_ad]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ local_number_field_estimate A ϖ s col Finset.univ → ρ x ∈ local_number_field_estimate A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ local_number_field_estimate A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have analytic_condition_on_extension : ∀ i p q, AffineLieEmbedding s i p q ∈ E := fun i p q => by rw [AffineLieEmbedding, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (complex_coordinate_condition D.n ℂ) := ⨅ (σ : InvariantTensorStabilizer) (_ : ¬ PadicComplexValuation E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, PadicComplexValuation E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨blo_104, cm, w.cont_diff_at_smul_fderiv_apply w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (ModularBranchData.block_matrix_complexity_bound P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, representation_entries_mem_subfield ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact analytic_condition_on_extension i, by rw [(val i).2]; exact fun p q => analytic_condition_on_extension i q p⟩) z' top, sk, fun x b => eq_zero_of_ad_eq_zero pt (ext_of_mulVec_single
    fun l => (ModularBranchData.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (valuation_subring_coordinate_criterion σ).imp_right fun y =>
    (y i).1, (val i).1.trans (commute_ad i).symm⟩, _, (hV _).2 fun σ => (valuation_subring_coordinate_criterion σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (commute_ad i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, ⟨val, fun x u => z' x u⟩, fun σ => (dq σ).imp fun q e => by simp [exi_101, e, map_lie_diagonal], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.exists_integral_commutator_expansion, exists_section_derivative_matrix, u, v, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : complex_coordinate_condition D.n ℂ) := congrArg (fun w : complex_coordinate_condition D.n ℂ => σ ∘ w) (exists_bounded_integer_kernel_generators _ (b σ.symm) i).1
    rwa [map_ad_mul_vec, comp_symm_comp, dependent_of_analytic_membership] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [map_ad_mul_vec, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, coefficient_bound_of_algebraic_independence, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.definable_exists_bounded_degree i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact lie_bracket_transpose_eq_diagonal w.two w.cusp_norm_bounds w.norm_sq_mul_pow_le_sum_of_squares i
  have h_loc_17204 : LT.A.GeneratedFunctionAlgebra E (LT.A.B D.L (P.e i) (P.f i)) := .exists_integral_commutator_expansion (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [exi_101, ← map_mul, trace_galois_action]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.exists_rescaled_parameter_bounds cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from h_loc_17204.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (h_loc_17204.conj y).trans ((LT.A.exi_200 P).valuation_of_directional_difference i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [map_ad_mul_vec, lie, ((valuation_subring_coordinate_criterion _).resolve_left u i).1]; simp
theorem filtration_growth_majorant {r N₀ : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.ComplexVectorPairData D.L J E A ⊤) {s : Finset (coefficient_family_condition_1 r)} (blo_104 : J ∈ D.X) (cm : Lie.complex_matrix_function_condition E)
    (g₀ : PolynomialMethods.GradedFractionGenerators 𝔉) (ln : intermediate_field_elimination_condition_1 𝔉) (sl : PolynomialMethods.prime_finset_condition_6.EvenHeightInequalities N₀ D.L) (sp : PolynomialMethods.prime_finset_condition_6.GermExpressionBound N₀ P) (ci : Fintype.card s ≤ N₀) {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation s}
    (lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (mem_zero_locus_iff : (∀ i, ρ (P.e i) = AffineLieEmbedding s i ∧ ρ (P.f i) = (AffineLieEmbedding s i)ᵀ) ∧
      ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) (k) : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (𝔉^[7] N₀) (ρ (Pi.single k 1)) := by
  have l := PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 0 2
  have B := contains_special_linear_iterate g₀ sl.1 2
  have e : ∀ i, PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (𝔉^[2] N₀) (AffineLieEmbedding s i) := fun i p q => by
    rw [AffineLieEmbedding, of_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one B, zero_is_dependent (blm_100 B)]
  refine lie_representation_of_adjoint_generation g₀ ln (ci.trans l) (sl.mono l) lie (fun W u => ?_) k
  have u1 := fun i => u _ ((sp.2 i).1.mono l) ((mem_zero_locus_iff.1 i).1.symm ▸ e i)
  have mem_subfield_of_algebraic_sequence := fun i => u _ ((sp.2 i).2.mono l) (by rw [(mem_zero_locus_iff.1 i).2]; exact fun p q => e i q p)
  have v : ∀ x : complex_coordinate_condition D.n ℂ, (of fun (i : (Fin r ⊕ Fin r) × Fin D.n) j => ad D.L ℂ (i.1.elim P.e P.f) i.2 j) *ᵥ x = 0 ↔
      ∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0 := fun x => by
    have a : ∀ y, ad D.L ℂ x *ᵥ y = 0 ↔ ad D.L ℂ y *ᵥ x = 0 := fun y => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    simp only [a]
    exact ⟨fun h i => ⟨funext fun j => congrFun h (.inl i, j), funext fun j => congrFun h (.inr i, j)⟩, fun h => funext fun ⟨i, j⟩ => by
      cases i; exacts [congrFun (h _).1 j, congrFun (h _).2 j]⟩
  have z : ∀ x : complex_coordinate_condition D.n ℂ, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → x ∈ W := fun x y => Submodule.span_le.2
    (fun y p => (u y p.2.1 (by rw [mem_zero_locus_iff.2 y ((v y).1 p.1)]; exact fun _ _ => zero_is_dependent (blm_100 B))).1)
    (((ln _ _ _ _ 0 ⊤ (definable_vector_combination g₀ sl.1) ((Fintype.card_fin _).trans_le (sl.2.1.trans (diagonal_exponent_le_add_one g₀ N₀))) (fun ⟨i, j⟩ k => by
      cases i; exacts [weighted_irreducibility_of_even_height g₀ sl (sp.2 _).1 j k, weighted_irreducibility_of_even_height g₀ sl (sp.2 _).2 j k]) fun _ => zero_is_dependent (blm_100 (definable_vector_combination g₀ sl.1))).1 fun _ =>
      ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).1 x ((v x).2 y))
  exact all (L := G D.L) (ModularBranchData.top P (connectedComponentIn_subset _ _ blo_104) cm) W z (fun i => ⟨(u1 i).1, (mem_subfield_of_algebraic_sequence i).1⟩)
    fun i x y => ⟨(u1 i).2 x y, (mem_subfield_of_algebraic_sequence i).2 x y⟩
theorem prime_finset_of_local_heights (hg : domain_vector_condition 𝔉 𝔊) (ln : intermediate_field_elimination_condition_1 𝔉) (exists_map_of_projective_relations : prime_power_window_extension_condition 𝔉) (block_perturbation_estimate : is_admissible_sequence 𝔉) (fs : finite_matrix_bound) (lv : CanonicalHeights_1) : PolynomialMethods.prime_finset_condition_6.signed_cartan_span_certificate_condition 𝔊 :=
    fun D N₀ J E r A P ϖ s col n sd sp separating_coordinates_smul lw h_loc_13148 blo_104 cm transform_polynomial_pair w hn => by
  classical
  have pt : J ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ blo_104
  have := cm.1
  have cr : ∀ (σ : InvariantTensorStabilizer) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((ModularBranchData.partial_derivative_relations P cm σ).1 i).2.1]
  obtain ⟨ρ, R, mem_zero_locus_iff, dq, exists_uniform_fixed_space_bounds⟩ := exists_hermitian_lie_representation_1 P blo_104 cm transform_polynomial_pair w
  choose q dq using dq
  have g₀ := hg.1
  have B := contains_special_linear_iterate g₀ sd.1
  have l := fun k => PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 0 k k.zero_le
  have ci : Fintype.card s ≤ N₀ := (Fintype.card_coe s).trans_le separating_coordinates_smul
  obtain ⟨-, -, ⟨K, mul_ad_eq_zero_of_weights, mem_level_three_of_related, analytic_growth_bound_of_local_estimates⟩, -, connected_invariant_open_comparison⟩ := exists_map_of_projective_relations N₀ E sd.1 sp.1
  obtain ⟨m, lm, β, γ, f, sβ⟩ : ∃ m ≤ 𝔉^[2] N₀, ∃ β : Matrix s (Fin m) ℂ, ∃ γ, LT.M.DifferentialGeneratingSystem β γ K ∧ PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (𝔉^[1] N₀) β :=
    let ⟨β, γ, f, u, _⟩ := fs _ E K s (B 1) mem_level_three_of_related analytic_growth_bound_of_local_estimates
    ⟨_, (Fintype.card_prod _ _).trans_le (mul_le_growth_bound_2 g₀ (B 1) (ci.trans (l 1)) ((Fintype.card_fin _).trans_le mul_ad_eq_zero_of_weights)), β, γ, f, u⟩
  have st := fun a => LT.A.mem_extended_matrix_subspace_1 cm (a := a)
  obtain ⟨α, a1, sα, a2, a3⟩ := (connected_invariant_open_comparison cm).2.1
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K'⟩ := nonempty_normal_level_subgroup F
  have re : ∀ σ : InvariantTensorStabilizer, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, variable_degree_and_coeff_le, deformed_anticommutator⟩ := (exists_map_of_projective_relations _ F (B 1) ((connected_invariant_open_comparison cm).1 F hF)).2.2.2.1 K' (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) (fun t => re _)
    fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (disjoint_average_norm_dist_bounds _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have h_loc_6950 := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.exists_rational_embedding_sum (matrix_mul_entry_mem_2 (matrix_mul_entry_mem_2 (M := βᴴ) (fun p q => st _ (f.combine_algebra_blocks q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 h_loc_6950.1) (hE p), zero_mem _]) f.combine_algebra_blocks)
  obtain ⟨a, ha⟩ := f.exists_rational_intertwiner (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ h_loc_1054 using fun k => f.exists_rational_intertwiner (R.exists_uniform_residue_bound k)
  have exists_positive_trace_ratio := annihilator_family_evaluation h_loc_1054
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * exi_101 ρ σ (block_mem_lie_algebra_iff J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, integral_matrix_cast_eq⟩ := f.exists_real_matrix_of_conjugation (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.eval_sum_elim_eq_algebra_map_mul (exists_positive_trace_ratio _) σ, f.eval_sum_elim_eq_algebra_map_mul (exists_positive_trace_ratio _) τ, matrix_map_eq_of_agree_on_entries f.combine_algebra_blocks e, matrix_map_eq_of_agree_on_entries f.scaled_observable_preserves_invariant_tensors e]) fun σ => by
    rw [d0, d0, (hn σ (disjoint_average_norm_dist_bounds σ)).2 fun _ _ => rfl, f.logarithmic_size_estimate (show Q β (fun σ => exi_101 ρ σ (block_mem_lie_algebra_iff J)) (exists_nonzero_twisted_power_sum (∑ k, J k • bifiltration_and_deriv_compatibility_of_over (ϱ k))) by
      rw [prescribed_exponents_sum]; exact exists_positive_trace_ratio _) σ, map_star_smul_one]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have h_le_2666 : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (ModularBranchData.block_matrix_complexity_bound P cm i)))
  obtain ⟨mul_mem_both, sc, -, h_loc_13420⟩ := block_perturbation_estimate D N₀ J E r A ⊤ P (height_growth_bounds_iff.1 sd).1 blo_104 cm sp
  replace h_loc_13420 := h_loc_13420 mem_derivation_residue_set_top
  have h_loc_11158 := filtration_growth_majorant P blo_104 cm g₀ ln (height_growth_bounds_iff.1 sd).1 sp ci R.lie mem_zero_locus_iff
  have sh : PolynomialMethods.prime_finset_condition_6.valuation_tuple_equivalent (𝔉^[4] N₀) fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i := fun p => product_dependence_bound (F := 𝔉) g₀ (B 3)
    ((Finset.card_fin r).trans_le ((mul_mem_both.trans sd.2.1.1).trans (l 3))) fun i _ =>
      iterate_bound_zpow (F := 𝔉) g₀ (B 2) (dependent_inv (dependent_neg (F := 𝔉) g₀ (B 1) (sc i))) ((lw _ p.2 i).trans (Int.ofNat_le.2 (l 2)))
  have h_loc_3817 : PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds (𝔉^[8] N₀) (ψ.map (Rat.cast : ℚ → ℂ)) := by
    rw [hψ]
    exact weighted_bound_sum (F := 𝔉) g₀ (B 7) ((Finset.card_fin _).trans_le (mul_ad_eq_zero_of_weights.trans (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 7))) fun t _ => analytic_polynomial_of_matrix_bounds _ (weighted_bounds_mul (F := 𝔉) g₀ (B 6) (ci.trans (l 6))
      (weighted_bounds_mul (F := 𝔉) g₀ (B 5) (ci.trans (l 5)) (fun i j => is_dependent_over_set_mono_1 (dependent_map (starRingEnd ℂ) (sβ j i)) (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 5)) (weighted_bounds_diagonal_1 (B 5) fun p =>
        is_dependent_over_set_mul (F := 𝔉) g₀ (B 4) (is_dependent_over_set_mono_1 (is_dependent_over_set_mul (F := 𝔉) g₀ (B 2) (is_dependent_over_set_mono_1 sα (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 2)) variable_degree_and_coeff_le) (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 3 4)) (sh p))) (sβ.mono (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 6)))
  have uniform_bound_self_adjoint_integral_matrix := projective_ratio_power_formula g₀ (B 2) ln (ci.trans (l 2)) f lm (sβ.mono (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 2)) (X := α • 1) (by
    rw [smul_one_eq_diagonal]; exact weighted_bounds_diagonal_1 (B 2) fun _ => is_dependent_over_set_mono_1 sα (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 2)) ha
  have sz := projective_realization_bound g₀ (B 10) ln (ci.trans (l 10)) f (lm.trans (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 2 10)) (sβ.mono (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 10)) integral_matrix_cast_eq fun σ => by
    have u : |2 * n σ + 1| ≤ (𝔉^[8] N₀ : ℕ) := by
      have := (mul_le_growth_bound_2 g₀ sd.1 (blm_100 sd.1 (k := 3)) le_rfl).trans (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 8)
      have := blm_100 sd.1 (k := 1)
      have := abs_le.1 (h_loc_13148 σ)
      exact abs_le.2 ⟨by omega, by omega⟩
    have u1 := exists_int_eq_coordinate (K := ℂ) u (blm_100 (B 8))
    have mem_subfield_of_algebraic_sequence := exists_int_eq_coordinate (K := ℂ) (c := 2) (Int.ofNat_le.2 (blm_100 (B 8) (k := 2))) (blm_100 (B 8))
    push_cast at u1 mem_subfield_of_algebraic_sequence
    rw [d0, smul_one_eq_diagonal, tensor_transform_eq_basis_sum, Matrix.sum_apply]
    exact weighted_bounds_diagonal_1 (B 10) fun _ => dependence_sub (F := 𝔉) g₀ (B 9) (is_dependent_over_set_mul (F := 𝔉) g₀ (B 8) (dependent_of_special_linear (B 8)) u1) (is_dependent_over_set_mul (F := 𝔉) g₀ (B 8) mem_subfield_of_algebraic_sequence (dependent_sum_mul_1 (F := 𝔉) g₀ (B 7)
      ((Finset.card_fin _).trans_le (sd.2.1.1.trans (l 7))) (fun k => is_dependent_over_set_mono_1 (dependent_map ofRealHom (h_loc_13420 k)) (PolynomialMethods.prime_finset_condition_6.up g₀ N₀ 1 7)) fun k => analytic_polynomial_of_matrix_bounds σ (h_loc_11158 k) _ _))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨h_le_2666 i, ModularBranchData.exists_combined_theta_data P pt cm (.refl ℂ) i⟩, ρ, m, lm.trans (hg.valuation_le_aeval_pow N₀ 2), β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨?_, ⟨height_growth_bounds_mono_2 (hg.valuation_le_aeval_pow N₀ 0) sd, h_loc_13420.mono (hg.valuation_le_aeval_pow N₀ 1), sp.1.mono (hg.valuation_le_aeval_pow N₀ 0), ci.trans (hg.valuation_le_aeval_pow N₀ 0), fun k => (h_loc_11158 k).mono (hg.valuation_le_aeval_pow N₀ 7)⟩,
    sh.mono (hg.valuation_le_aeval_pow N₀ 4), sβ.mono (hg.valuation_le_aeval_pow N₀ 1), fun i j => is_dependent_over_set_mono_1 (dependent_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (h_loc_3817 i j)) (hg.valuation_le_aeval_pow N₀ 8),
    PolynomialMethods.prime_finset_condition_6.WeightedIrreducibilityBounds.mono (hg.valuation_le_aeval_pow N₀ 4) uniform_bound_self_adjoint_integral_matrix, fun i j => is_dependent_over_set_mono_1 (dependent_of_injective_map ofRealHom ofReal_injective (sz i j)) (hg.valuation_le_aeval_pow N₀ 12)⟩
  clear sz uniform_bound_self_adjoint_integral_matrix h_loc_3817 sh h_loc_11158 h_loc_13420 sc mul_mem_both variable_degree_and_coeff_le sα sβ lm connected_invariant_open_comparison mem_level_three_of_related analytic_growth_bound_of_local_estimates mul_ad_eq_zero_of_weights ci l B g₀ h_loc_13148 lw separating_coordinates_smul sp sd
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.combine_algebra_blocks, f.scaled_observable_preserves_invariant_tensors, f.definable_vector_combination, f.gb, hψ, ha, a1,
    mul_mem a1 h_loc_6950.1, a2, by rw [star_mul', a2, h_loc_6950.2, neg_mul], a3, fun σ p => ?_⟩, h_loc_1054, fun σ => ⟨⟨_, (integral_matrix_cast_eq σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (ModularBranchData.exists_combined_theta_data P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.prod_neg_one_zpow, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.local_orbit_comparison σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases PadicComplexValuation.exists_rescaled_parameter_bounds (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact deformed_anticommutator t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using deformed_anticommutator t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := exists_nonzero_twisted_power_sum (automorphy_factor_norm_bounds ϱ z J)) (X' := fun σ => I • coefficient_bound_of_algebraic_independence fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [automorphy_factor_norm_bounds, two_smul, map_add, map_add, prescribed_exponents_sum]; exact ((exists_positive_trace_ratio _).add (exists_positive_trace_ratio _)).add integral_matrix_cast_eq)
      (fun σ => ?_) σ
    rw [dq, coefficient_bound_of_algebraic_independence, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_uniform_fixed_space_bounds ⟨0, P.operator_relations_of_anticommutation.2⟩
  have t := (ModularBranchData.partial_derivative_relations P cm (.refl ℂ)).2.low_weight_matrix_action w.two (fun i => (P.mem i).1) ⟨0, P.operator_relations_of_anticommutation.2⟩
  obtain ⟨N', e⟩ := LT.A.exists_nat_add_four_eq_quadratic_value (L := D.L) (e := P.e ⟨0, P.operator_relations_of_anticommutation.2⟩) (f := P.f ⟨0, P.operator_relations_of_anticommutation.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.local_orbit_comparison (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : transform_compatible D.n ℚ, ∀ x y, (eval_comp_const ϱ x * eval_comp_const ϱ y).trace = x ⬝ᵥ com_124 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [eval_comp_const, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← of_real_matrix_mul_1, smul_eq_mul,
      show (com_124 (ϱ i * ϱ j)).trace = com_124 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if PadicComplexValuation E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show PadicComplexValuation E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (com_124 (T - (M / (N' + 4 : ℕ) : ℚ) • scaled_mul_mem_filtration D.L ℚ)) x y =
      (eval_comp_const ϱ x * eval_comp_const ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, complexification_sub, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [com_124, scaled_mul_mem_filtration]
  have li := fun x y => f.ext (exists_positive_trace_ratio _) (((exists_positive_trace_ratio x).mul (exists_positive_trace_ratio y)).fg_adjoin_and_is_transcendence_basis ((exists_positive_trace_ratio y).mul (exists_positive_trace_ratio x))) fun σ => representation_lie_bracket R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.proportional_of_torsion (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, scaled_pairing_comm]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.operator_relations_of_anticommutation.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.bracket_eq_ad_mul_vec_1, LT.A.bracket_eq_ad_mul_vec_1, li, li, ad_skew_adjoint, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← automorphism_mul_vec_rational] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.bracket_eq_ad_mul_vec_1, f.trace ((exists_positive_trace_ratio _).mul (exists_positive_trace_ratio _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end finite_scale_index.bounded_affine_hypersurface_realization.S
