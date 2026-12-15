import P.ExistsBoundedAnnihilatorOfAeval_M73849
import P.ContDiffAtSmulFderivApply_M41664
import P.ValuationSpecialization_M30325

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization.S
open Matrix Complex finite_scale_index.L finite_scale_index.LT.M
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120)
open LT.A (InvariantTensorStabilizer PadicComplexValuation)
open Top.U (exists_homogeneous_polynomial_over_algebra minpoly_eq_of_monic_irreducible)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : BoundedLieFiltration} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ}
  {z : transform_compatible m ℝ} {n : InvariantTensorStabilizer → ℤ} {K : NormalLevelSubgroup E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : InvariantTensorStabilizer → InvolutionPreservingRepresentation ι} {c : transform_compatible m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem exists_hermitian_lie_representation {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.ComplexVectorPairData D.L J E A ⊤) {ϖ s col} (blo_104 : J ∈ D.X) (cm : Lie.complex_matrix_function_condition E) (transform_polynomial_pair : P.Full_1)
    (w : PositiveCartanMatrix A ϖ s col) : ∃ ρ, HermitianLieRepresentation D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (local_number_field_estimate A ϖ s col Finset.univ) ρ ∧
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
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, fun σ => (dq σ).imp fun q e => by simp [exi_101, e, map_lie_diagonal], fun i => ?_⟩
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
theorem quasiperiodic_lift_of_embedding_data (lv : CanonicalHeights_1) : signed_cartan_span_certificate_condition := fun D J E r A P ϖ s col n blo_104 cm transform_polynomial_pair w hn => by
  classical
  have pt : J ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ blo_104
  have := cm.1
  have cr : ∀ (σ : InvariantTensorStabilizer) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((ModularBranchData.partial_derivative_relations P cm σ).1 i).2.1]
  obtain ⟨ρ, R, dq, exists_uniform_fixed_space_bounds⟩ := exists_hermitian_lie_representation P blo_104 cm transform_polynomial_pair w
  choose q dq using dq
  obtain ⟨K⟩ := nonempty_normal_level_subgroup E
  obtain ⟨m, β, γ, f⟩ := exists_level_three_elimination K s
  have st := fun a => LT.A.mem_extended_matrix_subspace_1 cm (a := a)
  obtain ⟨α, a1, a2, a3⟩ := exists_primitive_residue_multiple K cm.2.1 st
  obtain ⟨F, _, hF⟩ := exists_real_subfield E
  obtain ⟨K'⟩ := nonempty_normal_level_subgroup F
  have re : ∀ σ : InvariantTensorStabilizer, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, deformed_anticommutator⟩ := K'.root_weight_of_positive_form (fun t => re _) (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) fun t => mul_ne_zero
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
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨h_le_2666 i, ModularBranchData.exists_combined_theta_data P pt cm (.refl ℂ) i⟩, ρ, m, β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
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
