import P.AlgebraicIndependentOfAdjoinEqTop_M07181
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data
open Matrix Complex Filter Topology PolynomialMatrixEvaluation_1 ResidueMatrices
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition valuation_subring_coordinate_criterion matrix_mul_action_eq_comp_apply one_matrix_action matrix_action_mem_of_maps_le local_parameter_action_1)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialExpansion_8 (relation_congr_on semilinear_relation_smul elimination_of_theta_pair exists_level_multiple_for_transform)
def exists_compatible_graded_theta_family : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D), ∃ (C : D.LevelIndexedCoordinateFamily) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AnalyticParametrization M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.GaloisLevelCompatibility σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.theta_pair_condition c (w 3) (C.θ 3) (C.θ 3)
namespace PolynomialMatrixReduction
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {Y : OrthogonalMatrixSplitting D} {N w : ℕ} {x y : complex_coordinate_condition D.n ℝ} {c d : RationalAndLocalMatrixData D} {f g : differential_generation_condition D} {ζ : ℂ} {e : transform_compatible D.n ℝ}
  {u v : ℕ → transform_compatible D.n ℤ} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (it : analytic_differentiability_condition_5) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (c2 : F.card_common_zeros_le_of_not_dvd) (un : siegel_family_polynomial_condition) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization)
theorem def_100 (Y : OrthogonalMatrixSplitting D) : AnalyticParametrization 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem homogeneous_elimination_symm {κ : Type} {a b : κ → ℂ} : HomogeneousEliminationData a b → HomogeneousEliminationData b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem homogeneous_elimination_trans {κ : Type} {a b c : κ → ℂ} : HomogeneousEliminationData a b → HomogeneousEliminationData b c → HomogeneousEliminationData a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include jacobian_matrix_identity
include it in
theorem move (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (bounded_aeval_int : adjoint_dilate_cover) (j : K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3)) (T : conjugate_point_condition c.σ (K.theta_pair_condition · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → differential_generation_condition D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.affine_pullback_mem ∧ FinitelyGeneratedRelAlgClosedBase D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y = x ∧ K.theta_pair_condition d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, evr_100, -, h_loc_16658, -, -, i⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := affine_lie_morphism_of_torsion_fixed D K _ _ _ (def_100 Y) b _ D.X ι n F' PolynomialExpansion_8.number_field_generation_bounds_self (bounded_aeval_int D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', le_one_sub_inv_mul, -, iterate_two_pow_le_ack, -, -, iterate_ack_le_higher_ack⟩ := (jacobian_matrix_identity D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [le_one_sub_inv_mul, a1, evr_100], iterate_two_pow_le_ack.trans a2, fun l => (iterate_ack_le_higher_ack _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, le_one_sub_inv_mul⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (jacobian_matrix_identity D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, evr_100]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => relation_congr_on jacobian_matrix_identity ((d3 _ _ _).1 (le_one_sub_inv_mul l))
    ((it D _).2.2 _ _ PolynomialExpansion_8.number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ ComplexMatrixNorms.integral_of_derivation_valuation_bounds jacobian_matrix_identity (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((ComplexMatrixNorms.paired_splitting_comparison jacobian_matrix_identity (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem exists_siegel_step_lift (a : K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : HomogeneousEliminationData (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.norm_kronecker_eq_mul 3, c.y' = arithmeticAction_1 δ x :=
  (def_100 Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (homogeneous_elimination_trans b (homogeneous_elimination_symm (elimination_of_theta_pair jacobian_matrix_identity a)))
include cn c2
include un in
theorem sta_101 (he : admissible_transform D e) (a : K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.theta_pair_condition d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (spe_100 : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, evr_100, blm_100, -, par_102⟩ := un D K _ _ _ (def_100 Y) e c d _ he a e1 spe_100 b
  obtain rfl := exists_embedding_transcendental_image c2 evr_100 c.ok.1 (blm_100.symm.trans e2)
  exact relation_congr_on jacobian_matrix_identity ((par_102 j f g).1 h) (fun x m => by rw [analytic_matrix_data.K.height_estimate_transform, L.matrix_lift_one, analytic_matrix_data.K.variable_sub_one_mem cn m]) fun _ _ => rfl
include it uniform_bound_self_adjoint_integral_matrix
theorem power_series_lift_comparison (is_compatible_lie_extension : 0 < N) (integral_block_form : 3 ∣ N) (h : CompatibleLevelCorrespondences K Y ζ d v) {A γ β} (m : γ ∈ D.norm_kronecker_eq_mul 3) (m' : β ∈ D.norm_kronecker_eq_mul 3) (a : PeriodUniformization K Y d N 1 1 A 1)
    (b : PeriodUniformization K Y d N 1 γ A β) : pairing_condition_of_abs_det_le (ZMod N) (v N) * pairing_condition_of_abs_det_le (ZMod N) γ.1 = pairing_condition_of_abs_det_le (ZMod N) β.1 * pairing_condition_of_abs_det_le (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.transcendence_basis_specialization_step N is_compatible_lie_extension integral_block_form
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := algebraic_independent_of_adjoin_eq_top cn is_compatible_lie_extension integral_block_form (one_mem _) (a.r jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form (one_mem _) (one_mem _) (p2.tendsto_of_flat_valuation_transfer cn jacobian_matrix_identity is_compatible_lie_extension integral_block_form (is_unit_of_product_field_automorphism (h.wr N is_compatible_lie_extension).1) p1))
  obtain ⟨β', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := l γ m
  rw [definable_formula_exists_arrays.1, coefficient_property_of_finite_expansion cn c2 is_compatible_lie_extension integral_block_form m' bracket_quadratic_form_le d.ok.1 (b.det cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form m) (b.r jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix is_compatible_lie_extension integral_block_form m' bracket_quadratic_form_le definable_formula_exists_arrays.2 _ d.ok.1)]
include reindex_sigma_of_admissible
theorem definable_exists_bounded_degree (el : orthogonal_splitting_polynomial_estimate) (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) (hk : valuation_condition_1) (mk : extended_lie_algebra) (he : admissible_transform D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : RationalAndLocalMatrixData D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → conjugate_point_condition c.σ (K.theta_pair_condition · (Y.w 3) (Y.η 3) (Y.η 3)) → PairedRepresentationBounds K Y (N₀ * M) c → ∃ u, CompatibleLevelCorrespondences K Y ζ c u ∧ ConjugatePeriodLattice M (u M) 1 := by
  obtain ⟨N₀, is_compatible_lie_extension, H⟩ := mk D e he
  refine ⟨N₀, is_compatible_lie_extension, fun M c M0 lie_word_functional_list z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (def_100 Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', FinitelyGeneratedRelAlgClosedBase D (Y.w N) f → D.OrthogonalTripotentDecomposition N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β,
      ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β → K.J c (Y.w N) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w N) f) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, PolynomialExpansion_8.height_estimate_transfer, PolynomialExpansion_8.height_estimate_transfer] at this
  have mul_le_small_rpow : ∀ N, 0 < N → 3 ∣ N → ∀ A B, PeriodUniformization K Y c N A 1 B 1 → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β ∈ D.norm_kronecker_eq_mul 3, ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β → PeriodUniformization K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => relation_congr_on jacobian_matrix_identity (nu N a b _ _ (PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible a (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a b (one_mem _) A l) m).2
      (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [transform_matrix_coordinate cn m q, one_mul]) fun x q => by rw [transform_matrix_coordinate cn m' q, one_mul]
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := H M ν M0 lie_word_functional_list t fun γ m => by
    have a := mul_pos is_compatible_lie_extension M0
    have b := lie_word_functional_list.mul_left N₀
    obtain ⟨τ, h_lt_532, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.norm_kronecker_eq_mul 3, PeriodUniformization K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      relation_congr_on jacobian_matrix_identity (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, evr_100, blm_100⟩ := (t.int _ a b γ m).1
    have := coefficient_property_of_finite_expansion cn c2 a b m evr_100 c.ok.1 ((q γ m).det cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix a b m)
      ((q γ m).r jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix a b m evr_100 (mul_le_small_rpow _ a b _ _ (q 1 (one_mem _)) γ m β evr_100 blm_100) _ c.ok.1)
    exact ⟨β * γ⁻¹, exists_witness_of_equiv_pullbacks (mul_mem evr_100 (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, blm_100]⟩
  have wr : ∀ N, 0 < N → directional_polynomial_function_condition (pairing_condition_of_abs_det_le (ZMod N) (u N)) := fun N a => modular_condition_iff_unit.2 ⟨(triple_sub_one_mul_eq_zero N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((conjugate_period_lattice_iff_local.1 k).trans (map_one _)))), (triple_sub_one_mul_eq_zero N a).1⟩
  refine ⟨u, ⟨z, G.1, conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 (mem_subfield_of_algebraic_sequence 3 M M0 lie_word_functional_list)).trans (exists_prime_le_of_derivative_det_not_mem lie_word_functional_list (conjugate_period_lattice_iff_local.1 u1))), mem_subfield_of_algebraic_sequence, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β, ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β → pairing_condition_of_abs_det_le (ZMod N) (u N) * pairing_condition_of_abs_det_le (ZMod N) γ.1 = pairing_condition_of_abs_det_le (ZMod N) β.1 * pairing_condition_of_abs_det_le (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact conjugate_period_lattice_iff_local.1 ((triple_sub_one_mul_eq_zero N a).2.2 γ m β b i)
  have pair_eq_code_of_equality := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.OrthogonalTripotentDecomposition N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (admissible_polynomial_family_estimate D K _ _ _ (def_100 Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible a (pair_eq_code_of_equality i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have ad_cube_apply_eq_ad_apply := generated_le_of_subset b m
    obtain ⟨β, evr_100, blm_100⟩ := (t.int N a b γ ad_cube_apply_eq_ad_apply).1
    have := matrix_specialization_of_nonzero_coord it p.1 (((uniform_bound_self_adjoint_integral_matrix D).2.2 γ _ _ (admissible_of_mem_level m)).1 p.1) c.ok.1 ((Ab.germ_relation_iff_eventually_equal K jacobian_matrix_identity q).1 (relation_congr_on jacobian_matrix_identity (nu N a b _ _ p (pair_eq_code_of_equality i) q γ ad_cube_apply_eq_ad_apply β blm_100)
      (fun _ _ => rfl) fun x r => exists_level_multiple_for_transform cn (pair_eq_code_of_equality i) (exists_witness_of_equiv_pullbacks evr_100 ((is_unit_of_product_field_automorphism (wr N a).1).mul_right_cancel (by
        rw [← cg γ ad_cube_apply_eq_ad_apply β blm_100, exists_entry_sub_one_eq_mul m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (valuation_subring_coordinate_criterion cn (admissible_of_mem_level m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := exists_invertible_matrix_of_embeddings a b f1
  have p : PeriodUniformization K Y c N A 1 1 1 := fun l => relation_congr_on jacobian_matrix_identity (f2 l) (fun x q => by rw [level_action_eval_eq cn a b (one_mem _) q, hA x q])
    fun x q => by rw [level_action_eval_eq cn a b (one_mem _) q, one_mulVec]
  have q := mul_le_small_rpow N a b _ _ ((p.period_uniformization_change_basis cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, lift_compatibility_of_intertwining⟩ := (t.int N a b β m).2
  have r : pairing_condition_of_abs_det_le (ZMod N) (δ * β).1 = pairing_condition_of_abs_det_le (ZMod N) β.1 := by rw [Units.val_mul, map_mul, exists_entry_sub_one_eq_mul g2, one_mul]
  have m' := mul_mem (generated_le_of_subset b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ lift_compatibility_of_intertwining, fun l => relation_congr_on jacobian_matrix_identity (q γ g1 _ m' lift_compatibility_of_intertwining l) (fun _ _ => rfl) fun x hx => by rw [sum_eq_of_congruent cn a b m' m r hx]⟩

include complex_of_rooted_direction_system un
theorem local_valuation_matrix_reduction (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (norm_sq_mul_pow_le_sum_of_squares : MatrixNorms_1.compact_domain_coordinate_bound) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (bounded_aeval_int : adjoint_dilate_cover) (nm : matrix_descent_1) (exists_alg_equiv_of_fixed_values : analytic_polynomial_extension_condition_3) (admissible_polynomial_family_estimate : local_valuation_hypothesis_2)
    (hk : valuation_condition_1) (mk : extended_lie_algebra) : exists_compatible_graded_theta_family := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, complex_linear_part_basis, -⟩ := f670928 D
  obtain ⟨N₁, ι, _, γ, n1, h_mem_1711, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero⟩ := exists_finite_level_transforms count_le_succ_height_mul_pi norm_sq_mul_pow_le_sum_of_squares f670928 real_matrix_estimate_1 D
  choose N₀ n0 X using fun ζ => definable_exists_bounded_degree (K := K) (Y := Y) (ζ := ζ) cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix c2 reindex_sigma_of_admissible el admissible_polynomial_family_estimate hk mk he
  choose! ξ h_loc_10258 h_loc_41 using exists_alg_equiv_of_fixed_values D K Y
  obtain ⟨h_arg_11155, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_primitive_residue_multiple (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [h_loc_10258 _ (mul_pos (n0 0) three_pos), (complex_linear_part_basis _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = h_arg_11155) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ h_arg_11155 = h_arg_11155 ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨h_arg_11155, fun _ => rfl, fun _ => ⟨map_zeta_ratio_inv_action, fun σ k => ⟨k, h ▸ determinant_product_equations_of_fintype σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := exists_primitive_residue_multiple {h_arg_11155, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [map_zeta_ratio_inv_action, h_loc_10258 _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ unit_equation_ratio_height_le four_tuple_coordinates using hz
  obtain rfl := unit_equation_ratio_height_le 3 rfl
  have tt : ∀ {σ N}, conjugate_point_condition σ (PairedRepresentationBounds K Y N) → conjugate_point_condition σ (K.theta_pair_condition · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have uni_109 : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ CompatibleLevelCorrespondences K Y (ζ 3) c u ∧ ConjugatePeriodLattice M (u M) 1 ∧
      HomogeneousEliminationData (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := h_loc_41 _ (mul_pos (n0 0) a) σ ((four_tuple_coordinates M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := X 0 M c a b (map_zero _) (fun i j => determinant_product_equations_of_fintype _ ((four_tuple_coordinates M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have pair_eq_code_of_equality := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((four_tuple_coordinates M a).2 _ s).1 }, mem_subfield_of_algebraic_sequence, homogeneous_elimination_symm (homogeneous_elimination_trans ⟨t, t0, rfl⟩ (elimination_of_theta_pair jacobian_matrix_identity (θ' := fun x => t • Y.η M x)
      fun i => relation_congr_on jacobian_matrix_identity (p 1 (one_mem _) i) (fun x q => exists_level_multiple_for_transform cn (pair_eq_code_of_equality i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (exists_level_multiple_for_transform cn (pair_eq_code_of_equality i) (one_mem _) q)))⟩
  have theta_transform_condition : ∀ {c d u v} M, 0 < M → 3 ∣ M → CompatibleLevelCorrespondences K Y (ζ 3) c u → CompatibleLevelCorrespondences K Y (ζ 3) d v → ∀ A (β : ι → matrix_transformation_group D.n), PeriodUniformization K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.norm_kronecker_eq_mul 3 ∧ CanonicalAnticommutationRelations K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ PeriodUniformization K Y d _ 1 (γ i) A (β i)) → ConjugatePeriodLattice M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      conjugate_period_lattice_iff_local.2 (((conjugate_period_lattice_iff_local.1 (p.co M _ a' (dvd_mul_left _ _))).trans (conjugate_period_lattice_iff_local.1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        power_series_lift_comparison cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix c2 a' (b.mul_left _) q (h_mem_1711 i) (s i).1 r (s i).2.2⟩))).trans (conjugate_period_lattice_iff_local.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have multivariate_polynomial_analytic_hypothesis : ∀ {c u} N, 0 < N → 3 ∣ N → CompatibleLevelCorrespondences K Y (ζ 3) c u → ∃ A, ∃ β : ι → matrix_transformation_group D.n, PeriodUniformization K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.norm_kronecker_eq_mul 3 ∧ CanonicalAnticommutationRelations K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.transcendence_basis_specialization_step N a b
    choose β hβ using fun i => l _ (h_mem_1711 i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.tendsto_of_flat_valuation_transfer cn jacobian_matrix_identity a b (is_unit_of_product_field_automorphism (p.wr N a).1) k.1, hβ⟩
  have number_field_mv_polynomial_condition : ∀ {c u}, c.σ = .refl ℂ → CompatibleLevelCorrespondences K Y (ζ 3) c u → ∃ δ ∈ D.norm_kronecker_eq_mul 3, c.y' = arithmeticAction_1 δ c.y ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := exists_siegel_step_lift jacobian_matrix_identity p.sec_103 c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, spe_100, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix el c d1 c.ok.1
        fun _ _ => conjugate_period_lattice_iff_local.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := multivariate_polynomial_analytic_hypothesis _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => sta_101 (f := f) (g := g) cn jacobian_matrix_identity c2 un he q.sec_103 p.sec_103 (s.trans e1.symm) e2.symm (d2.trans spe_100.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 (p.co N _ a' (dvd_mul_left _ _))).trans (exists_prime_le_of_derivative_det_not_mem (dvd_mul_left _ _) (conjugate_period_lattice_iff_local.1
        (theta_transform_condition _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have filtration_integrability_condition_1 : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → CompatibleLevelCorrespondences K Y (ζ 3) c u → CompatibleLevelCorrespondences K Y (ζ 3) d v → ConjugatePeriodLattice M (v M) (u M) →
      HomogeneousEliminationData (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := p.exi_104 cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := fou_104.mul jacobian_matrix_identity q (t.trans ite_102.symm)
    obtain ⟨δ, d1, d2, d3⟩ := number_field_mv_polynomial_condition (by rw [derivation_coordinate_eq_sum, ist_101, s]; exact c.σ.symm_trans_self) coordinate_ratio_bound
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, exists_witness_of_equiv_pullbacks d1 (by
      rw [← conjugate_period_lattice_iff_local.1 (d3 M a), map_mul, conjugate_period_lattice_iff_local.1 k, mul_eq_one_comm.1 (iterate_five_apply M a)]), by rw [← tensor_valuation_bound, d2, deriv_eq_sub_base_value, ite_101]⟩
  choose! 𝒯 h_arg_3353 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ CompatibleLevelCorrespondences K Y (ζ 3) c u,
    fun M a b => ⟨(h_arg_3353 M a b).1, (four_tuple_coordinates M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (modular_condition_iff_unit.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := uni_109 M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := uni_109 M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, homogeneous_elimination_trans closed_pair_orbit_bound (filtration_integrability_condition_1 M a b p1.symm p2.symm projection_eq_of_bracket_eq_zero q (conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 k).trans (conjugate_period_lattice_iff_local.1 transpose_mul_form_eq_form_mul).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact number_field_mv_polynomial_condition s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := uni_109 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := p.exi_104 cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix
    exact ⟨v, ⟨d, ist_101, ite_101, ite_102, fou_104⟩, fun N a => conjugate_period_lattice_iff_local.2 (by rw [map_mul, map_one, iterate_five_apply N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul jacobian_matrix_identity q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := multivariate_polynomial_analytic_hypothesis M a b p
    obtain ⟨A, β, r, t⟩ := multivariate_polynomial_analytic_hypothesis _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.norm_kronecker_eq_mul 3)
    obtain ⟨d, d1, d2, d3, analytic_complexity_bound⟩ := move jacobian_matrix_identity it affine_lie_morphism_of_torsion_fixed bounded_aeval_int p.sec_103 (tt (h_loc_41 _ (mul_pos (n0 0) three_pos) _ (determinant_product_equations_of_fintype _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : transform_compatible _ ℂ) *ᵥ abs_sum_le_of_forall_le Y M 1 x) l) fun l x => ((1 : transform_compatible _ ℂ) *ᵥ abs_sum_le_of_forall_le Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ abs_sum_le_of_forall_le Y M 1 x) l) fun l x => (A *ᵥ abs_sum_le_of_forall_le Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a b o 1 l).1, (PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible a (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a' b' o 1 l).1, (PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible a' (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a' b' (h_mem_1711 i) 1 l).1, (PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible a' (exists_valuation_comparison_family uniform_bound_self_adjoint_integral_matrix a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, projection_eq_of_bracket_eq_zero, -⟩ := uni_109 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := exists_siegel_step_lift jacobian_matrix_identity d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact elimination_of_theta_pair jacobian_matrix_identity projection_eq_of_bracket_eq_zero.sec_103)
    obtain ⟨n, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix el c e1 c₁.ok.2.1
      fun _ _ => conjugate_period_lattice_iff_local.2 rfl
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound⟩ := projection_eq_of_bracket_eq_zero.mul jacobian_matrix_identity mixed_sum_le_cube polynomial_bound_by_sixth_power
    replace derivation_coordinate_eq_sum : j.σ = c.σ := by rw [derivation_coordinate_eq_sum, power_growth_estimate_of_le_pow, p1]; rfl
    replace tensor_valuation_bound : d.y' = j.y' := e2.trans (tensor_valuation_bound.trans eight_mul_sq_le_add_three_cube).symm
    have k := fun {f g} => sta_101 (f := f) (g := g) cn jacobian_matrix_identity c2 un he coordinate_ratio_bound.sec_103 d3 (d1.trans derivation_coordinate_eq_sum.symm) (d2.trans (deriv_eq_sub_base_value.trans p2).symm) tensor_valuation_bound
      (Y.bs _ a' b').1
    have q := conjugate_period_lattice_iff_local.1 (theta_transform_condition M a b p coordinate_ratio_bound A β (fun l => k (analytic_complexity_bound (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (analytic_complexity_bound (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value.trans p2, rfl, coordinate_ratio_bound⟩, conjugate_period_lattice_iff_local.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, ist_101, ite_101, rfl, ite_102⟩ fou_104
    obtain ⟨s, s0, s1⟩ := filtration_integrability_condition_1 M a b (ist_101.trans derivation_coordinate_eq_sum.symm) (ite_101.trans (deriv_eq_sub_base_value.trans p2).symm) coordinate_ratio_bound ite_102 (conjugate_period_lattice_iff_local.2 ((conjugate_period_lattice_iff_local.1 fou_104).trans q))
    have := elimination_of_theta_pair jacobian_matrix_identity (θ := fun x => (1 : transform_compatible _ ℂ) *ᵥ abs_sum_le_of_forall_le Y M 1 x) (θ' := fun x => A₀ *ᵥ abs_sum_le_of_forall_le Y M 1 x) fun l => analytic_complexity_bound (.inl l)
    simp only [one_mulVec, level_action_eval_eq cn a b (one_mem _) d.ok.1, level_action_eval_eq cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, tensor_valuation_bound] at this
    exact homogeneous_elimination_trans (homogeneous_elimination_symm this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.sec_103⟩
omit cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix c2 un reindex_sigma_of_admissible in
theorem iff_exists_bounded_block_data (ch : monic_division_continuity_condition) (h : exists_compatible_graded_theta_family) : splitting_analytic_polynomial_bound := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end PolynomialMatrixReduction
end finite_scale_index.analytic_matrix_data
