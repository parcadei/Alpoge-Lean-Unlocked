import P.TrdegOfIndependentCoordinatePolynomial_M05280
import P.EventuallyNormSubFderivLeSecondVariabl_M63126

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT SiegelGeometry.scalar_extension_condition_1
open Top (hypersurface_root_condition)
open polynomial_differentiation_condition_1 (com_124 has_valuation_pullback_bounds)
variable {S : DerivationEmbeddingInvariance} {D D' D'' : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}

variable (S U y) in
def SubexponentialWeightedAction (𝒰 : Set (RootCorootAxioms D'.n)) (α : ThetaOrbitSeparation D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ derivation_residue_set W, ∃ k t,
  (S.C D').GeneratedFunctionAlgebra k x ∧ (S.C D').arithmetic_point_condition k x B ∧ finrank ℚ k ≤ B ∧ BoundedCentralizerWitness D' x (U.map α.mulVecLin) t B ∧ frame_kernel_comparison D D' U α y x
theorem exists_extension_matrix_data (X : Ext S) (ty : linearized_chart_valuation_condition) (exists_rational_intertwiner_of_weight_vanishing : global_valuation_condition_1 S) (r1 : maximal_valuation_difference S) (pow_100 : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2)
    (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (fd : F.multivariate_polynomial_hypothesis_2) (cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility) (p0 : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (integral_base_of_positive_level : multivariate_polynomial_condition_29) {α : ThetaOrbitSeparation D D'} {U₀} (h : D.Hom D' α) (s : hypersurface_root_condition D' U₀)
    (cr : has_valuation_pullback_bounds D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (RootCorootAxioms D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, hypersurface_root_condition D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → embedded_point_condition D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.norm_kronecker_eq_mul 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → SubexponentialWeightedAction S U y 𝒰 (inv_height_bound_iff_mul_mem γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.SmallRangeSequence U₀ (exists_positive_trace_ratio α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, mem_real_span_of_rational_duals.2 fun φ => linear_map_comp_rat_mul_vec φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (count_le_succ_height_mul_pi _ _ _ (lie_compatible_of_small_range (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, pow_100⟩ := pow_100 D'
  have fin : {W | hypersurface_root_condition D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.subalgebra_compatibility U N₀ ∧ ∃ y, D'.CompatibleValuationFamily P c₀ y ∧ D'.lie_subspace_compatible U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.complexity_select_option.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := eventually_norm_sub_fderiv_le_second_variable fin fun W u => r1 D' W u.1
  obtain ⟨c₃, exists_factorial_unit_bound⟩ := eventually_norm_sub_fderiv_le_second_variable PP.finite_toSet fun P _ => exists_uniform_valuation_exponent_2 separating_coordinates_smul count_le_succ_height_mul_pi lie_normalizer_reduction_1 cont_diff_at_smul_fderiv_apply p0 t1 D' P c0
  obtain ⟨c₄, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing D' cr
  obtain ⟨e₁, evr_100⟩ : Int_100 fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, blm_100⟩ : Int_100 fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B ist_101 h1 ex z b => ?_⟩
  have eta_pos := h1.1
  have map_zeta_ratio_inv_action : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace evr_100 := evr_100 Z (by omega)
  replace blm_100 := (blm_100 Z (by omega)).trans b
  beta_reduce at evr_100 blm_100
  obtain ⟨k₁, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hm y k η ist_101 h1
  replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans map_zeta_ratio_inv_action))
  obtain ⟨γ, g1, P, g2, lift_compatibility_of_intertwining⟩ := pow_100 _ mul_106.1
  refine ⟨γ, g1, fun i => ?_⟩
  have weighted_projectors_mul_inverse := (((lv D' 3).1 γ).1 g1).1
  have h' := homogenize_mul_2 h ((lv D' 3).2 γ weighted_projectors_mul_inverse).2.2
  have i' : ∀ a ∈ U, (inv_height_bound_iff_mul_mem γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← matrix_mul_inv_and_inv_mul γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := frame_comparison_mul_vec (U := U) h' ist_101.1
  have e' := w.eventually_common_zero_condition ex i' ((Submodule.map_mono ex.2.1).trans (map_submodule_le_transformed h' ist_101.1))
  rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ * α) *ᵥ y = arithmeticAction_1 γ (W.aeval_eq_zero_iff_of_prime_relation α y) by rw [matrix_transform_mul_1, ← mulVec_mulVec, local_approximation_bound.action_matrix_mul_vec]; rfl] at w e'
  have o := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action weighted_projectors_mul_inverse (lie_compatible_of_small_range (a0 y ist_101.1))).1
  have m := local_approximation_bound.mem_residue_set_map (γ := γ) (a0 y ist_101.1).2.2
  have u := And.intro (modular_condition_map weighted_projectors_mul_inverse s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.subalgebra_compatibility U N₀ ∧ ∃ y, D'.CompatibleValuationFamily P c₀ y ∧ D'.lie_subspace_compatible U y}) g2
    ⟨local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse n0, _, lift_compatibility_of_intertwining, o⟩)
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := arithmetic_point_action_1 g1 mul_106.1 lift_compatibility_of_intertwining.1 (norm_embedding_le_mul_height_of_ne_zero (η' := (Z ^ c₁ : ℕ)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace mul_106 := (integral_base_of_positive_level D' _ k₁ _ mul_106).1 γ g1
  obtain ⟨c', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := r1 _ u
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := definable_formula_exists_arrays _ m k₁ _ _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection e'
  replace power_growth_estimate_of_le_pow : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast power_growth_estimate_of_le_pow).trans
    ((pow_le_pow (by omega) (by omega) bracket_quadratic_form_le).trans ((le_self_add.trans le_self_add).trans evr_100))
  obtain ⟨c'', eva_104, definable_exists_finite_coefficient_data⟩ := exists_factorial_unit_bound P g2
  obtain ⟨t, x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := definable_exists_finite_coefficient_data _ (U.map (inv_height_bound_iff_mul_mem γ * α).mulVecLin) _ (Z ^ e₁) (by omega) lift_compatibility_of_intertwining m u.1.1 (box_parametrization_map fun a _ =>
    ⟨_, l a, mulVec_mulVec a (inv_height_bound_iff_mul_mem γ) α⟩) e' ⟨N, power_growth_estimate_of_le_pow, n1⟩ ⟨N₀, by omega, local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse n0⟩
  have normal_level_polynomial_bound := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) eva_104
  obtain ⟨k', -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := exists_rational_intertwiner_of_weight_vanishing _ k₁ _ _ t x _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (ultrafilter_bounded_linearized_chart e'.1) (det_den_mul_1 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (ad_vanishes_on_chart.symm ▸ x1) (ad_vanishes_on_chart.symm ▸ cubic_parameter_bound.block_perturbation_estimate.1) (delta_le_initial_mul_pow_two.trans (Int.ofNat_le.2 (normal_level_polynomial_bound.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have definable_determinant_product_equations : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) power_growth_estimate_of_le_pow
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans blm_100)
  have h_loc_15742 := normal_level_polynomial_bound.trans (le_add_self.trans blm_100)
  exact ⟨i', _, u, x, deformed_anticommutator, k', t, deriv_eq_sub_base_value, norm_embedding_le_mul_height_of_ne_zero tensor_valuation_bound le_rfl definable_determinant_product_equations, Nat.cast_le.1 (derivation_coordinate_eq_sum.trans definable_determinant_product_equations), ⟨⟨cubic_parameter_bound.eventually_common_zero_condition.1, cubic_parameter_bound.eventually_common_zero_condition.2.imp fun _ v =>
    ⟨v.1.trans h_loc_15742, v.2⟩⟩, cubic_parameter_bound.block_perturbation_estimate.1, fun j => (cubic_parameter_bound.block_perturbation_estimate.2.1 j).trans (Int.ofNat_le.2 h_loc_15742), cubic_parameter_bound.block_perturbation_estimate.2.2⟩,
    Matrix.one_mul (inv_height_bound_iff_mul_mem γ * α) ▸ w.comp (frame_kernel_comparison_one x1) fun a v => ⟨a, v, rfl⟩⟩
theorem exists_rescaled_parameter_bounds (pa : modular_divisibility S) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (pc : joint_weight_filtration) {𝒰 𝒰'} (cr : has_valuation_pullback_bounds D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, hypersurface_root_condition D' W) (s' : ∀ W ∈ 𝒰', hypersurface_root_condition D'' W) : ∃ c : ℕ, ∀ U y (α : ThetaOrbitSeparation D D')
      (α' : ThetaOrbitSeparation D D'') B e e' (ψ : InvolutionPreservingRepresentation D''.n D'.n ℂ), 2 ≤ B → D.lie_subspace_compatible U y → SubexponentialWeightedAction S U y 𝒰 α B → SubexponentialWeightedAction S U y 𝒰' α' B →
      AuxiliaryHypotheses D'.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D' (U.map α.mulVecLin))) e → AuxiliaryHypotheses D''.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ψ *ᵥ com_124 α *ᵥ a = (e' * com_124 α') *ᵥ a) → representation_bound (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := eventually_norm_sub_fderiv_le_second_variable (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩
    ⟨i', W', w', x', m', k₂, _, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := iterate_two_pow_le_ack.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have analytic_complexity_bound := d2.comp auxiliary_height_bound (box_parametrization_map fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := evr_100.2.1
  obtain ⟨N, ⟨n1, j, power_growth_estimate_of_le_pow⟩, polynomial_bound_by_sixth_power⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (valuation_le_one_of_aut a1 le_sup_left inferInstance)
    (norm_embedding_le_mul_height_of_ne_zero a2 le_sup_left le_rfl) (valuation_le_one_of_aut evr_100 le_sup_right inferInstance) (norm_embedding_le_mul_height_of_ne_zero blm_100 le_sup_right le_rfl) le_one_sub_inv_mul par_102.eventually_common_zero_condition.1 par_102.eventually_common_zero_condition.2
    ⟨⟨matrix_condition_iff_auxiliary.2 h, matrix_condition_iff_auxiliary.2 h'⟩, ⟨le_antisymm (box_parametrization_map (box_parametrization_map fun a u => ⟨a, u, (d3 a u).symm⟩)) (box_parametrization_map fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨box_parametrization_map (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (analytic_complexity_bound.2 a u).1⟩⟩, p1, fun a u => (mul_vec_eq_on_span (B := e' * com_124 (α' * β))
          (box_parametrization_map fun a u => by rw [← mulVec_mulVec, complexify_quadratic_matrix_mul_vec, d3 a u, mulVecLin_apply, ← complexify_quadratic_matrix_mul_vec, ← complexify_quadratic_matrix_mul_vec, p2 _ (ex_mem_closed_unit_ball u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => galois_compatibility_of_anticommutation map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate pc ⟨le_one_sub_inv_mul.eventually_common_zero_condition.1.1, analytic_complexity_bound⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 def_100)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast polynomial_bound_by_sixth_power).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using power_growth_estimate_of_le_pow i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem eval_zero_or_eventually_ne_zero (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (sp : tagged_matrix_inverse_separation_condition) {α : ThetaOrbitSeparation D D'} (h : D.Hom D' α) (m : FiniteEvaluationScheme D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.IntegralMatrices_2.valuation_approximation_of_dedekind count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((frame_comparison_mul_vec h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem exists_map_of_aeval_eq_zero_iff (X : Ext S) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (sp : tagged_matrix_inverse_separation_condition) (on : Sym_100.local_automorphism_compatibility_criterion) (D : IsHypersurfacePresentation) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → IsHypersurfacePresentation) (α : ∀ j, ThetaOrbitSeparation D (E j)) (β : ∀ j, ThetaOrbitSeparation (E j) D), (∀ j, D.Hom (E j) (α j) ∧ has_valuation_pullback_bounds (E j) ∧ ∃ U₀, hypersurface_root_condition (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, embedded_point_condition D U y → FiniteEvaluationScheme D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.complexity_select_option.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (Sym_100.SeparatingFormFamily (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 spe_100 using fun j : {j // ¬ p j} => X.complexity_select_option.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (spe_100 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => complex_coordinate_condition (E j).n ℚ) j)), fun j => ⟨homogenize_mul_2 (d1 j).2.2.1 ⟨(spe_100 j).2.2.1, (spe_100 j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex exi_136 a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (eval_zero_or_eventually_ne_zero count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp (d1 j).2.2.1 exi_136).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := frame_comparison_mul_vec (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (embedded_point_iff_unique_periodic_preimage.1 ex).2.2 U le_rfl exi_136.1.2 ex.1 (w.base_point_free_of_frame_comparison (U' := ⊤) i (fun _ _ => trivial) (base_point_free_of_quotient_relation on c w.1))

end finite_scale_index.indexed_polynomial_row.R
