import P.LieWordBoundOfInjectiveSumElim_M63997
import P.Cone_M71771
import P.PermutedCoordinateValuationGap_M68241
import P.ExistsThetaMemMulWithSmulIdentity_M78096
import P.MatrixActionComp_M70550
import P.ExistsExponentialSummability_M08397

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric finite_scale_index.Z.Ari_100 finite_scale_index.analytic_matrix_data.K
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lie_norm_bound lie_matrix_norm_bound canonical_heights)
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2 differential_height_family_condition)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition matrix_mul_action_eq_comp_apply)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_matrix_data (height_estimate_of_quartic_duplication)
open finite_scale_index.W (TaggedMatrixPreservation)
open SiegelGeometry.F (exists_valuation_comparison_family exists_intermediate_field_with_indep_generators vanishing_of_homogeneous_saturation)
variable {D : IsHypersurfacePresentation} {M w r Δ k : ℕ} {x y : complex_coordinate_condition D.n ℝ} {V : RootCorootAxioms D.n} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f F : complex_coordinate_condition D.n ℝ → ℂ} {g : transform_compatible D.n ℝ}
  {B : Set (complex_coordinate_condition D.n ℝ)} {β β' γ : matrix_transformation_group D.n}

theorem gen_eq_adjoin_of_range_eq (h : D.GeneralPosition_1 B x) (g : γ ∈ D.norm_kronecker_eq_mul 3) (b : β ∈ D.norm_kronecker_eq_mul 3) (m : arithmeticAction_1 γ x ∈ arithmeticAction_1 β '' B) : arithmeticAction_1 β '' B = arithmeticAction_1 γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.matrix_mul_action_eq_comp_apply, h.2 _ (mul_mem (inv_mem b) g) (by rwa [matrix_mul_action_eq_comp_apply, ← e, inverse_action_action])]
theorem is_closed_analytic_locus : IsClosed (D.analytic_sequence_of_auxiliary_hypotheses V y) := (lie_norm_bound _ _ _ D.mem).2.2.2.1.inter
  ((derivation_residue_set V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem ne_zero_of_order_eq_one (E : TaggedMatrixPreservation D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.exists_nilpotent_stabilizer y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem graph_coordinates_norm_le (E : TaggedMatrixPreservation D 3 w z Δ) (M0 : 0 < M) (h : D.OrthogonalTripotentDecomposition M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (norm_root_le_of_homogeneous_coeff a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (ne_zero_of_order_eq_one E m) (c y m)⟩
theorem exists_column_choice_for_det_product (coordinate_bound_of_growth : finite_scale_index.F.mv_polynomial_elimination_property) (h : D.lie_subspace_compatible V y) (ge : D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses V y) → x' ∈ D.analytic_sequence_of_auxiliary_hypotheses V y := by
  have fin := ((coordinate_bound_of_growth D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (lie_norm_bound _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := exists_ring_maps_with_nilpotent_images u h
  refine b (arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses V y) ⟨⟨⟨γ, (((canonical_heights D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ rescaled_vector_mem u m.1⟩,
    c ▸ is_closed_analytic_locus, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((gen_eq_adjoin_of_range_eq ge (one_mem _) u (by rwa [analytic_on_complex_ball.P.one_matrix_action])).trans (L.one_matrix_action _)).le ⟨x', m, e.symm⟩
theorem exists_character_of_lie_compatibility (red : valuation_reduction_principle) (witt_linear_map : finite_scale_index.F.multivariate_polynomial_data_condition) (definable_of_prime_presentations : finite_scale_index.F.exists_general_position_point_in_open) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (h : D.lie_subspace_compatible V y) :
    ∃ j, ∃ χ ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul 3) j, (∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, χ x ≠ 0) ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, χ x ≠ 0 → D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses V y) x := by
  obtain ⟨y₀, -, ge⟩ := definable_of_prime_presentations D V y _ h isOpen_univ ⟨y, trivial, mem_own_neighborhood h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => witt_linear_map D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.norm_kronecker_eq_mul 3, Y = arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses V y)
  obtain ⟨j, χ, a, b, e⟩ := projection_of_general_position (transfer_invariant_valuation_predicate D (D.norm_kronecker_eq_mul 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses V y ∩ arithmeticAction_1 β' '' D.analytic_sequence_of_auxiliary_hypotheses V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((gen_eq_adjoin_of_range_eq ge (inv_mem v) u (by rw [e, inverse_action_action]; exact s.1)).trans
        (gen_eq_adjoin_of_range_eq ge (inv_mem v) u' (by rw [e, inverse_action_action]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := exists_ring_maps_with_nilpotent_images u h
    obtain ⟨U', a', e'⟩ := exists_ring_maps_with_nilpotent_images u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← local_approximation_bound.chart_fiber_eq m.2, ← local_approximation_bound.chart_fiber_eq m'.2, show D.analytic_sequence_of_auxiliary_hypotheses U x ∩ D.analytic_sequence_of_auxiliary_hypotheses U' x = D.analytic_sequence_of_auxiliary_hypotheses (U ⊓ U') x from Set.ext fun s => by
      simp only [IsHypersurfacePresentation.analytic_sequence_of_auxiliary_hypotheses, L.derivation_residue_inf, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact exists_iterated_relation_witness bounded_aeval_int al three_pos dvd_rfl (L.lie_subspace_compatible_inf ((polynomial_continuity_2 D _ _ a).1 x m).1 ((polynomial_continuity_2 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 β x ∈ arithmeticAction_1 β' '' D.analytic_sequence_of_auxiliary_hypotheses V y → arithmeticAction_1 β' '' D.analytic_sequence_of_auxiliary_hypotheses V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (matrix_transformation_group D.n)),
      D.perturbed_intersection_bound (D.analytic_sequence_of_auxiliary_hypotheses V y) {x | D.CompatibleValuationFamily P c x} | ∃ β ∈ D.norm_kronecker_eq_mul 3, Y = arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((canonical_heights D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : arithmeticAction_1 β x ∈ arithmeticAction_1 (β * γ⁻¹) '' D.analytic_sequence_of_auxiliary_hypotheses V y := ⟨_, s, by rw [matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (inverse_action_action β x).symm⟩
  have : arithmeticAction_1 (γ * β⁻¹) '' (arithmeticAction_1 β '' D.analytic_sequence_of_auxiliary_hypotheses V y) = arithmeticAction_1 (γ * β⁻¹) '' (arithmeticAction_1 (β * γ⁻¹) '' D.analytic_sequence_of_auxiliary_hypotheses V y) := congrArg _ e
  rwa [← L.matrix_mul_action_eq_comp_apply, ← L.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.one_matrix_action] at this

theorem cone_extension_bound (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (c : HomogeneousConePresentation D) (E : TaggedMatrixPreservation D 3 w z Δ) (M0 : 0 < M) (a : D.CompactDomainData) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D g)
    (fx : ∀ j, g *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j))) {k' f'} (com_109 : 0 < k') (h' : D.OrthogonalTripotentDecomposition M k' f') (lo : analytic_on_complex_ball.wit_100 a k' f')
    (h : D.OrthogonalTripotentDecomposition M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖height_estimate_of_quartic_duplication D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have submodule_size_bound := a.exists_finite_valuation_cover_2.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => bounded_relation_complexity_of_section_coordinate.2 x (a.exists_finite_valuation_cover_2.2 m)
  obtain ⟨η, eta_pos, O, -, h_arg_1771, -, ext⟩ := matrix_lattice_of_coprime_level D M a _ M0 submodule_size_bound kX
  obtain ⟨Θ, ana_103, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (submodule_size_bound.image_of_continuousOn (((L.hypersurface_analytic_matrix_condition D).1 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).1.mono kX))
    ).exists_bound_of_continuousOn (ana_103.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) h_arg_1771))
  obtain ⟨C₂, h2⟩ := a.exists_finite_valuation_cover_2.1.exists_bound_of_continuousOn (((analytic_on_complex_ball.P.continuous_on_directional_derivative c (analytic_on_complex_ball.P.automorphy_factor_mem cn (g.map ofReal)).1).mono
    a.exists_finite_valuation_cover_2.2).inv₀ fun x m => (automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate (a.exists_finite_valuation_cover_2.2 m)).1)
  obtain ⟨C₃, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := graph_coordinates_norm_le E M0 (mul_comm k' w ▸ orthogonal_decomposition_pow h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.exists_finite_valuation_cover_2.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have adjoint_intertwining_eq := analytic_on_complex_ball.Y.product_automorphism_of_coordinates L.zilber_pink_height_bound_holds_2 a fun j => I * t j
  have aG := Z.PolynomialDifferentials_2.product_automorphism_of_real_1 bounded_relation_complexity_of_section_coordinate.1
  have cm : g.map ofReal * D.e2 (a.complex_linear_combination_1 fun j => I * t j) = D.e2 (a.complex_linear_combination_1 fun j => I * t j) * g.map ofReal := by
    have := Z.PolynomialDifferentials_2.quadratic_embedding_mul_vec aG (mul_nonsing_inv _ aG.1) (a.complex_linear_combination_1 fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.complex_linear_combination_1 (fun j => I * t j) = a.complex_linear_combination_1 fun j => I * t j by
      rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j))) from funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero],
        ← L.complexify_mul_vec_1, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (analytic_on_complex_ball.Y.action_iff_mul_action L.zilber_pink_height_bound_holds_2 m0 adjoint_intertwining_eq tr aG).1 (Z.PolynomialDifferentials_2.real_pair_transform_of_mul_vec bounded_relation_complexity_of_section_coordinate tr.1)
  have derivation_coordinate_eq_sum := ((cn D).1 _ adjoint_intertwining_eq _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 derivation_coordinate_eq_sum
  rw [(automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate m0).2] at derivation_coordinate_eq_sum
  have e1 := e _ (bounded_relation_complexity_of_section_coordinate.2 _ m0) (h_arg_1771 ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (im j))
    ((analytic_on_complex_ball.Y.action_iff_mul_action L.zilber_pink_height_bound_holds_2 m0 aG (Z.PolynomialDifferentials_2.real_pair_transform_of_mul_vec bounded_relation_complexity_of_section_coordinate m0) adjoint_intertwining_eq).2 t1)
  have evr_100 := h1 (fun j => SiegelGeometry.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.Moc_103.norm_ex_imaginary M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have def_100 := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have par_102 : ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ com_109.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at def_100
    rw [mul_pow]
    exact def_100.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) com_109.ne')) (by positivity))
  unfold height_estimate_of_quartic_duplication
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate tr.1).1 (automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate m0).1).2 (derivation_coordinate_eq_sum.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.automorphy_factor_pow_ne_zero_and_continuous _ x₀‖]
  exact mul_le_mul evr_100 (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) par_102 k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans evr_100)

def SubexponentialWeightedAction (M w k : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (B : Set (complex_coordinate_condition D.n ℝ)) (F : complex_coordinate_condition D.n ℝ → ℂ) : Prop := F ∈ D.affine_pullback_mem ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ '' B = B → ∀ y ∈ D.X, F (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.GeneralPosition_1 B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem exists_extension_matrix_data (cn : smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (eventually_one_le_weighted_norm_sq : analytic_on_complex_ball.Y.continuous_residue_condition) (exists_injective_matrix_extension : analytic_on_complex_ball.analytic_matrix_condition) (c : HomogeneousConePresentation D) (E : TaggedMatrixPreservation D 3 w z Δ) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
    (n : D.lie_subspace_compatible V y) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D g) (fx : ∀ v ∈ derivation_residue_set V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses V y = D.analytic_sequence_of_auxiliary_hypotheses V y → g * exists_congruent_lift_of_small_coordinates ℝ γ = exists_congruent_lift_of_small_coordinates ℝ γ * g) (h : D.OrthogonalTripotentDecomposition M (w * k) f) :
    SubexponentialWeightedAction M w k z (D.analytic_sequence_of_auxiliary_hypotheses V y) (height_estimate_of_quartic_duplication D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.norm_kronecker_eq_mul M) s x (m : x ∈ D.X) => height_estimate_arithmetic_action cn bounded_relation_complexity_of_section_coordinate bounded_relation_complexity_of_section_coordinate u (cm γ (generated_le_of_subset lie_word_functional_list u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, local_orbit_comparison, lo⟩ := eventually_one_le_weighted_norm_sq D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖height_estimate_of_quartic_duplication D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, com_109, h', l⟩ := lo a m; cone_extension_bound cn matrix_lattice_of_coprime_level c E M0 a bounded_relation_complexity_of_section_coordinate (fun j => fx _ (L.rational_cast_mem_real_span (b j))) com_109 h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c bounded_relation_complexity_of_section_coordinate h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := local_orbit_comparison x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, exists_injective_matrix_extension, -⟩ := exists_injective_matrix_extension D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (generated_le_of_subset lie_word_functional_list u) (exists_injective_matrix_extension _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (arithmeticAction_1 γ x) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.exists_valuation_comparison_family i).2 γ (generated_le_of_subset lie_word_functional_list u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (((canonical_heights D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem analytic_continuation_of_tagged_preservation (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (affine_lie_morphism_of_torsion_fixed : Z.algebraic_dependence_condition_2) (ry : Z.global_valuation_condition_4) (ib : Z.number_field_valuation_hypothesis_1) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : finite_scale_index.F.mv_polynomial_elimination_property)
    (c : HomogeneousConePresentation D) (E : TaggedMatrixPreservation D 3 w z Δ) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (n : D.lie_subspace_compatible V y) (ir : function_family_on_set (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) (D.analytic_sequence_of_auxiliary_hypotheses V y)) {j χ y₀}
    (c1 : χ ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) j) (frame_residual : y₀ ∈ D.analytic_sequence_of_auxiliary_hypotheses V y) (c2 : χ y₀ ≠ 0) (curve_point_vanishing_of_fiber_hypotheses : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, χ x ≠ 0 → D.GeneralPosition_1 (D.analytic_sequence_of_auxiliary_hypotheses V y) x)
    (h : SubexponentialWeightedAction M w k z (D.analytic_sequence_of_auxiliary_hypotheses V y) F) : ∃ j, ∃ H ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) j, ∃ G ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) (j + w * k), (∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.dyadic_quadratic_valuation_bound.2.1.ne'
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  obtain ⟨hF, law, C, C0, norm_sq_mul_pow_le_sum_of_squares⟩ := h
  have variable_degree_and_coeff_sum_le : D.analytic_sequence_of_auxiliary_hypotheses V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => exists_column_choice_for_det_product (x := x) coordinate_bound_of_growth n
  have sum_mul_map_sub_sum := (al D M _ θ 𝒯 M0 lie_word_functional_list b V y n).1
  generalize D.analytic_sequence_of_auxiliary_hypotheses V y = B at *
  have valuation_subring_coordinate_criterion : ∀ i, (z · i) ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) w := fun i => analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E.exists_valuation_comparison_family i)
  have aeval_mem_span_of_quotient_span := G.dyadic_quadratic_valuation_bound.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (variable_degree_and_coeff_sum_le frame_residual))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (ne_zero_of_order_eq_one E (variable_degree_and_coeff_sum_le frame_residual))
  obtain ⟨T, hT, power_growth_estimate_of_le_pow⟩ := b.model.exists_bounded_eliminant_of_invariant_family _ (variable_degree_and_coeff_sum_le frame_residual)
  obtain ⟨⟨pr, hz, -⟩, mul_106⟩ := ((mul_106 _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ sum_mul_map_sub_sum ⟨y₀, mem_orbit_closure_of_mem frame_residual, n0⟩) fun a =>
    (a (vanishing_of_homogeneous_saturation θ c₀ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(closed_iff_separated_by_functions.1 sum_mul_map_sub_sum.1).1 m.1, m.2⟩))).1
  rw [hz] at mul_106
  have homogeneous_frobenius_lift : ∀ x ∈ B, θ x c₀ ≠ 0 → exists_intermediate_field_with_indep_generators θ c₀ x ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨mem_orbit_closure_of_mem m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (exists_intermediate_field_with_indep_generators θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [div_eq_of_sub_lt_inv_sq, ev_algebra_map_mul q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.transfer_invariant_valuation_predicate (exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate (valuation_subring_coordinate_criterion i₀) K) (valuation_subring_coordinate_criterion i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : complex_coordinate_condition D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (exists_intermediate_field_with_indep_generators θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have homogeneous_system_of_integral_extension : ∀ u ∈ zeroLocus ℂ (vanishing_of_homogeneous_saturation θ c₀ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.GeneralPosition_1 B x ∧ θ x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := mul_106 u m ⟨T, hT, a.2⟩
    have q := elimination_data_of_arithmetic_action b v (variable_degree_and_coeff_sum_le s)
    rw [projective_ratio_map q, hp x (variable_degree_and_coeff_sum_le s)] at a
    exact ⟨x, curve_point_vanishing_of_fiber_hypotheses x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (right_coordinate_ne_zero q c₀).1 e, (projective_ratio_map q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.GeneralPosition_1 B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → exists_intermediate_field_with_indep_generators θ c₀ x' = exists_intermediate_field_with_indep_generators θ c₀ x →
      Φ (exists_intermediate_field_with_indep_generators θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 mul_vec_eq_zero_of_det_ne_zero using fun u (h : ∃ x, D.GeneralPosition_1 B x ∧ θ x c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (variable_degree_and_coeff_sum_le t1.1) _ (variable_degree_and_coeff_sum_le m)).1 (homogeneous_elimination_of_weighted_matrix (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (mul_vec_eq_zero_of_det_ne_zero _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (exists_intermediate_field_with_indep_generators θ c₀ x) = s at *
    have e1 : θ (arithmeticAction_1 γ s) c₀ = _ * θ s c₀ := (aeval_mem_span_of_quotient_span c₀).2 γ v s (variable_degree_and_coeff_sum_le t1.1)
    have e2 : z (arithmeticAction_1 γ s) i₀ = _ * z s i₀ := (valuation_subring_coordinate_criterion i₀).2 γ v s (variable_degree_and_coeff_sum_le t1.1)
    have complex_block_matrix := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (generated_le_of_subset lie_word_functional_list v) m) s (variable_degree_and_coeff_sum_le t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) s = J at complex_block_matrix
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w complex_block_matrix
    generalize J ^ w = J' at this
    field_simp
  have exists_uniform_period_bound_1 : ∀ x, D.GeneralPosition_1 B x → θ x c₀ ≠ 0 → ‖Φ (exists_intermediate_field_with_indep_generators θ c₀ x)‖ ≤ C * ‖fun i => eval (exists_intermediate_field_with_indep_generators θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (variable_degree_and_coeff_sum_le a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_sq_mul_pow_le_sum_of_squares x a) (by positivity)
  obtain ⟨C', hC'⟩ := valuation_eval_le_coeff_sum_mul_pow a1
  obtain ⟨α, β, h_ne_zero_720, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (exists_intermediate_field_with_indep_generators θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := homogeneous_frobenius_lift y₀ frame_residual n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (variable_degree_and_coeff_sum_le frame_residual)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 power_growth_estimate_of_le_pow i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := homogeneous_system_of_integral_extension u m a
    refine ⟨(exists_uniform_period_bound_1 x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (variable_degree_and_coeff_sum_le s1.1)).1, (c.bij.2 x (variable_degree_and_coeff_sum_le s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, projection_eq_of_bracket_eq_zero⟩ := affine_lie_morphism_of_torsion_fixed D M _ θ 𝒯 M0 lie_word_functional_list b c c₀ v mv s2
    have ana_103 := fun f (o : D.DifferentiablePointGerm f) => (integral_of_derivation_valuation_bounds f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((ana_103 _ (aeval_mem_span_of_quotient_span c₀).1.1).inv s2).pow w).mul ((ana_103 _ (valuation_subring_coordinate_criterion i₀).1.1).pow K)).pow k).mul (ana_103 _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [projection_eq_of_bracket_eq_zero, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((ana_103 _ (aeval_mem_span_of_quotient_span c₀).1.1).continuousAt.eventually_ne s2),
      ((c.ana_103.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations
    obtain ⟨x, r1, r2, rfl⟩ := homogeneous_system_of_integral_extension u definable_determinant_product_equations definable_formula_exists_arrays
    have e := bracket_quadratic_form_le ⟨x, variable_degree_and_coeff_sum_le r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (variable_degree_and_coeff_sum_le r1.1) _ (c.bij.1 _ eva_104).1).1 (homogeneous_elimination_of_weighted_matrix r2 definable_exists_finite_coefficient_data (congrFun e))
    exact hΦ x r1 r2 _ (normal_level_polynomial_bound ⟨γ, generated_le_of_subset lie_word_functional_list o, x, r1.1, e'⟩) definable_exists_finite_coefficient_data e
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := is_algebraic_of_forall_valuation_subrings (a := α) (k := k) ib pr h_ne_zero_720 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := homogeneous_system_of_integral_extension u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ exists_uniform_period_bound_1 x s1 s2
  obtain ⟨commutator_eq_generator, fa, evr_100, blm_100⟩ := exists_homogeneous_specialization G.transfer_invariant_valuation_predicate aeval_mem_span_of_quotient_span c₀ α
  obtain ⟨ScaleDominates, fb, def_100, par_102⟩ := exists_homogeneous_specialization G.transfer_invariant_valuation_predicate aeval_mem_span_of_quotient_span c₀ β
  have hH := mul G.transfer_invariant_valuation_predicate (exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate (aeval_mem_span_of_quotient_span c₀) (commutator_eq_generator + 1)) (exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate (valuation_subring_coordinate_criterion i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.transfer_invariant_valuation_predicate def_100 hH rfl, _, mul G.transfer_invariant_valuation_predicate evr_100 (mul G.transfer_invariant_valuation_predicate (exists_uniform_valuation_bound_of_is_algebraic G.transfer_invariant_valuation_predicate (aeval_mem_span_of_quotient_span c₀) (ScaleDominates + 1 + w * k)) (valuation_subring_coordinate_criterion i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ def_100 _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => h_ne_zero_720 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ frame_residual), Q, bracket_quadratic_form_le, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((par_102 x a).symm.trans (vanishes_on_iterated_span def_100 variable_degree_and_coeff_sum_le e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace ist_100 := ne_zero_pow (Nat.succ_ne_zero _) ist_100
  replace matrix_criterion_of_valuation_reduction := ne_zero_pow (Nat.succ_ne_zero _) matrix_criterion_of_valuation_reduction
  replace def_101 := right_ne_zero_of_mul ((par_102 x ist_100).symm.trans_ne def_101)
  obtain ⟨tendsto_inv_pow_at_top_zero, e⟩ := hβ _ (homogeneous_frobenius_lift x m ist_100) def_101
  obtain ⟨x', r1, r2, add_le_mul_add_div⟩ := homogeneous_system_of_integral_extension _ (homogeneous_frobenius_lift x m ist_100) tendsto_inv_pow_at_top_zero
  replace e := ((hΦ x' r1 r2 x m ist_100 add_le_mul_add_div.symm).symm.trans (congrArg Φ add_le_mul_add_div)).trans e
  have analytic_at_of_local_condition : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ist_100)) (pow_ne_zero _ matrix_criterion_of_valuation_reduction))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [blm_100 x ist_100, par_102 x ist_100, ← (eq_div_iff def_101).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) ist_100
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := definable_formula_exists_arrays _ (homogeneous_frobenius_lift x m ist_100) def_101 (t / l x)
    rwa [← e, a2 x (variable_degree_and_coeff_sum_le m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ analytic_at_of_local_condition] at this

theorem height_bound_of_valuation_bounds (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (eventually_one_le_weighted_norm_sq : analytic_on_complex_ball.Y.continuous_residue_condition) (exists_injective_matrix_extension : analytic_on_complex_ball.analytic_matrix_condition) (red : valuation_reduction_principle) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot)
    (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : finite_scale_index.F.lie_normalizer_reduction_2) (c2 : finite_scale_index.F.card_common_zeros_le_of_not_dvd) (witt_linear_map : finite_scale_index.F.multivariate_polynomial_data_condition) (coordinate_bound_of_growth : finite_scale_index.F.mv_polynomial_elimination_property) (definable_of_prime_presentations : finite_scale_index.F.exists_general_position_point_in_open) (ex : fib_100.adjoint_exp_orbit_criterion) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle)
    (affine_lie_morphism_of_torsion_fixed : Z.algebraic_dependence_condition_2) (ry : Z.global_valuation_condition_4) (ib : Z.number_field_valuation_hypothesis_1) (dg : height_bound_condition_3) (ind : analytic_differentiability_condition_3) : hypersurface_action_compatibility := by
  intro D w r z Δ M V y y₁ d E M0 lie_word_functional_list n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ derivation_residue_set (D.exists_common_valuation_denominator V), ∀ v ∈ derivation_residue_set V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.ad_mul_vec_eq_neg_swap, L.mem_centralizer_iff_ad_mul_vec_eq_zero.1 a v b, neg_zero]
  have e0 : ∀ v ∈ derivation_residue_set V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.ad_sub_1, z0 _ m.2 v b])
  have n1 : D.lie_subspace_compatible V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.rational_cast_mem_real_span a)]; exact n.2.2 x a⟩
  have com_109 : ∀ {y y₁}, D.lie_subspace_compatible V y → (∀ v ∈ derivation_residue_set V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → derivation_residue_set V ⊓ D.pp y ≤ derivation_residue_set V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.ad_mem_of_mem_derivation_residue n.2.2 v a.1)).trans (L.ad_sq_eq_neg n.1 a.2)⟩⟩
  have em : D.dyadic_quadratic_valuation_bound V y = D.dyadic_quadratic_valuation_bound V y₁ := by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, (com_109 n e0).antisymm (com_109 n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, AnalyticPolynomials_1, DedekindArithmetic_10⟩ := (ex D _ y₁ ((polynomial_continuity_2 D _ y (count_le_succ_height_mul_pi D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D (NormedSpace.exp (ad D.L ℝ Y)) := L.exp_ad_preserves_locus D Y
  have fx : ∀ v ∈ derivation_residue_set V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.ContinuousMatrix.exp_ad_mul_vec.1 _ _).1 0 v ((z0 Y AnalyticPolynomials_1 v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses V y₁ = D.analytic_sequence_of_auxiliary_hypotheses V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * exists_congruent_lift_of_small_coordinates ℝ γ = exists_congruent_lift_of_small_coordinates ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (lie_normalizer_reduction_1 D V y₁).1 n1
    have a := L.mul_ad_eq_ad_mul (((canonical_heights D 3).1 γ).1 u).1 Y
    rw [show exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ Y = Y from (L.mul_vec_mem_of_generators (W := LinearMap.eqLocus (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ cartier_operator_of_perfect_field v) (action_matrix_mul_vec γ)).symm.trans ((L.lifted_matrix_mul_vec _ v).trans (congrArg cartier_operator_of_perfect_field ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.mem_matrix_centralizer_iff.2 fun x q => L.mem_matrix_centralizer_iff.1 b x (le q)))))) AnalyticPolynomials_1] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at DedekindArithmetic_10 bounded_relation_complexity_of_section_coordinate fx cm
  have ir := (count_le_succ_height_mul_pi D V y₁ n1).2.2.2.2.2.2.2.1
  have h_loc_13177 : function_family_on_set (exists_local_analytic_test D (D.norm_kronecker_eq_mul M)) _ := field_condition_of_nonempty_compatible ir ⟨_, mem_own_neighborhood m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, frame_residual, curve_point_vanishing_of_fiber_hypotheses⟩, integer_ring_criterion_of_saturation⟩ := exists_character_of_lie_compatibility red witt_linear_map definable_of_prime_presentations polynomial_continuity_2 bounded_aeval_int al n1
  obtain ⟨δ, -, le, -, -, last⟩ := exists_uniform_height_constants dg ind count_le_succ_height_mul_pi E ⟨M0, lie_word_functional_list, le_rfl, generated_le_of_subset lie_word_functional_list⟩ n1 dl
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  refine fun k => local_bound_mono (restriction_bound_of_multiple_weight (transfer_invariant_valuation_predicate D _) (field_condition_of_nonempty_compatible (count_le_succ_height_mul_pi D V y n).2.2.2.2.2.2.2.1 ⟨_, mem_own_neighborhood n.1⟩) wei_121
    (m := δ * (k + 1) ^ D.dyadic_quadratic_valuation_bound V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have exists_extension_matrix_data := fun i => exists_extension_matrix_data cn matrix_lattice_of_coprime_level eventually_one_le_weighted_norm_sq exists_injective_matrix_extension c E M0 lie_word_functional_list n1 bounded_relation_complexity_of_section_coordinate fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => analytic_continuation_of_tagged_preservation dyadic_quadratic_valuation_bound affine_lie_morphism_of_torsion_fixed ry ib mul_106 bounded_aeval_int al coordinate_bound_of_growth c E M0 lie_word_functional_list n1 h_loc_13177 (analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) c1) frame_residual curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation (exists_extension_matrix_data i)
  have hH := witt_filtration_finset_prod (transfer_invariant_valuation_predicate D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ frame_residual)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (h_loc_13177.2 _ _ _ (h1 i) _ (witt_filtration_finset_prod (transfer_invariant_valuation_predicate D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      height_estimate_of_quartic_duplication D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (transfer_invariant_valuation_predicate D _) (h2 i)
      (witt_filtration_finset_prod (transfer_invariant_valuation_predicate D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (analytic_on_complex_ball.P.pointwise_sum_mem Finset.univ fun i => (intertwining_condition D).smul_mem (exists_extension_matrix_data i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := bounded_relation_complexity_of_section_coordinate.1.1
  have bracket_quadratic_form_le := ((cn D).2.1 g bounded_relation_complexity_of_section_coordinate).1.2 x q.1
  have spe_100 : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨bracket_quadratic_form_le, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, spe_100, ← DedekindArithmetic_10])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, height_estimate_of_quartic_duplication, spe_100, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate bracket_quadratic_form_le).1)

end finite_scale_index.indexed_polynomial_row.differential_independence_3
