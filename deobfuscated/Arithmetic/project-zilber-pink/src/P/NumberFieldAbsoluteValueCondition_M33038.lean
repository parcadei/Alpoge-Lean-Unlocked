import P.ExistsGermInOrbit_M56542

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PadicComplexValuation
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.Z.Ari_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
variable {s : ℕ} {w : BoundedProjectionData s} {D : IsHypersurfacePresentation} {c : HomogeneousConePresentation D} {C : D.LevelIndexedCoordinateFamily} {k : ℕ}

variable (D) in
def coordinate_function_condition (Ψ : complex_coordinate_condition D.n ℝ → ℝ) (e : ℕ) (u : D.norm_kronecker_eq_mul 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.norm_kronecker_eq_mul 3, Ψ (arithmeticAction_1 γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.norm_kronecker_eq_mul 3, ∀ γ : D.norm_kronecker_eq_mul 3, Ψ (arithmeticAction_1 γ.1 y) ≤ u (γ * δ)
lemma exists_uniform_theta_exponent (cn : smooth_continuity_condition_2) (mult : summable_orbit_majorant_condition) (weighted_norm_sq_invariant : number_field_valuation_bound) (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, coordinate_function_condition D (fun y => C₀ * bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k n y * sum_100 D y ^ e) e u := by
  obtain ⟨e, u, exists_injective_matrix_extension, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := weighted_norm_sq_invariant D _ _ _ k (def_100 C) exists_valuation_comparison_family (e + n)
  have symmetric_shear_conjugation : ∀ y, 0 ≤ sum_100 D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((symmetric_shear_conjugation _).trans (hu _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (bilinear_index_nonneg n)) (symmetric_shear_conjugation y), exists_injective_matrix_extension.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have def_101 := analytic_on_complex_ball.P.one_le_log_norm_discr_sum (arithmeticAction_1 δ y)
  have ist_100 : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k := le_add_of_nonneg_right (by unfold analytic_on_complex_ball.sum_100; positivity)
  have evr_100 : bilinear_indexed_matrix (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction_1 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [bilinear_indexed_matrix, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ def_101 (e.le_add_right n)) (pow_le_pow_right₀ ist_100 (n.le_add_left e))
      (by positivity) (by positivity)) Moc_103.valuation_witness_nonneg
  have blm_100 := (le_mul_of_one_le_right (bilinear_index_nonneg n) (one_le_pow₀ def_101)).trans evr_100
  simp only [fun γ : D.norm_kronecker_eq_mul 3 => indexed_matrix_action cn (def_100 C) exists_valuation_comparison_family γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left blm_100 C0) (hu y m γ) (symmetric_shear_conjugation _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹, fun γ => ?_⟩
  have := hu _ (rescaled_vector_mem d m) (γ * (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹)
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, show (γ * (⟨δ, d⟩ : D.norm_kronecker_eq_mul 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (bilinear_index_nonneg n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left evr_100 C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : BoundedProjectionData s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ} {Ψ : complex_coordinate_condition D.n ℝ → ℝ}
  {u : D.norm_kronecker_eq_mul 3 → ℝ} {p : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {z : BoundedProjectionData s → BoundedProjectionData c.N} (K : exists_germ_in_orbit (C.θ 3) i c₁ (D.analytic_sequence_of_auxiliary_hypotheses U p) F q m e' Ψ) (J : coordinate_function_condition D Ψ e u)
  (L : Sig_100 M 𝒜) (exists_preimage_of_mem_degree_zero : 𝒜 0 = 1) (local_orbit_comparison : ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L exists_preimage_of_mem_degree_zero local_orbit_comparison p1
lemma exists_summable_local_majorant (h : FilteredRationalSection (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : AffineLieMorphism c z 𝒜 c₀ β w) :
    ∃ v : D.norm_kronecker_eq_mul M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.norm_kronecker_eq_mul M, ‖homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, analytic_bound_of_sum⟩ := projection_growth_estimate h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have exists_injective_matrix_extension : Summable fun γ : D.norm_kronecker_eq_mul M => u ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.norm_kronecker_eq_mul M => (⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩ : D.norm_kronecker_eq_mul 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.ana_103.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (exists_injective_matrix_extension.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [analytic_bound_of_sum, l.eventually_nhds, h.2, norm_sq_mul_pow_le_sum_of_squares] with w' analytic_bound_of_sum l y r γ
  have := signed_level_set_estimate K J.1 L exists_preimage_of_mem_degree_zero local_orbit_comparison l (A := exists_uniformization_lattice s) analyticAt_const x1 (fun j _ => analytic_bound_of_sum j) c₁ γ.2
  have o := aeval_eq_zero_of_specialization_2 y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p _ = _ from congrFun (right_frame_restriction exists_preimage_of_mem_degree_zero c₁ p) c₁, exists_intermediate_field_with_indep_generators, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (exists_uniformization_lattice s w') = 1 from Matrix.ext fun a b => by simp [exists_uniformization_lattice, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (pt_mem_of_mem_chart l.self_of_nhds.2.1)).1 ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma analytic_germ_comparison_1 (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, monodromy_comparison_condition c (C.θ 3) c₁ p I z →
      ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ z) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ≠ 0) :
    weighted_section_coordinate_bound (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (optional_basis_element L C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨Ξ, h_loc_23822⟩ : ∃ Ξ : (BoundedProjectionData s → _) → BoundedProjectionData s → ℂ, ∀ β w z, AffineLieMorphism c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ z) w :=
    ⟨fun β w => ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F (mul_vec_affine_eq c γ (Classical.epsilon fun z => AffineLieMorphism c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.lift_unique_of_jacobian L uniform_points_of_dehomogenization_2 (Classical.epsilon_spec (p := fun z => AffineLieMorphism c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        series_eq_sum_homogeneous f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul hp p0 hT h n m x0 e
    refine ⟨fun β' k => (h_loc_23822 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (h_loc_23822 β w z l).symm, ?_, fun A x bound_mono_left x1 analytic_bound_of_sum j => ?_⟩
    · obtain ⟨v, sum_mul_map_sub_sum, wed_100⟩ := exists_summable_local_majorant K J L exists_preimage_of_mem_degree_zero local_orbit_comparison p1 h l
      obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.eventually_nhds_iff_ball.1 (wed_100.and l)
      exact (analytic_at_tsum_of_norm_le tendsto_inv_pow_at_top_zero sum_mul_map_sub_sum (fun γ => homogeneous_term_ball_bound f2 fun w' k => ⟨analytic_at_affine_action γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (affine_action_mem_and_point_eq γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (h_loc_23822 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (pt_mem_of_mem_chart l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.norm_kronecker_eq_mul M => (⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩ : D.norm_kronecker_eq_mul 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [h_loc_23822 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (signed_level_set_estimate K J.1 L exists_preimage_of_mem_degree_zero local_orbit_comparison l bound_mono_left x1 analytic_bound_of_sum j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, generated_le_of_subset (prime_power_modulus_comparison L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := filtered_rational_section_of_twist (c := c) uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul L exists_preimage_of_mem_degree_zero hp p0 h e
  rw [h_loc_23822 β _ z l, e1]
  exact nz z b

omit K J L exists_preimage_of_mem_degree_zero local_orbit_comparison p1
theorem number_field_absolute_value_condition_60 : absolute_value_of_comparison_and_extension := by
  intro intermediate_field_analytic_condition_holds analytic_condition_of_trace sec analytic_condition_of_graded_generators dyadic_quadratic_valuation_bound cn _ _ _ mult analytic_real_estimate tb weighted_norm_sq_invariant tendsto_diagonal_of_uniform uniform_points_of_dehomogenization_2 analytic_finite_bound_of_metric differential_condition_of_modular_data norm_kronecker_eq_mul D C p hp c₁ p1
  obtain ⟨c, -⟩ := analytic_condition_of_graded_generators D
  obtain ⟨k, -, hk⟩ := (def_100 C).full
  have exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := exists_galois_rigid_equations (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → transform_compatible D.n ℚ}, Sig_100 M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      GaloisRigidEquations (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, FilteredRationalSection (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ∧ AffineLieMorphism c z 𝒜 c₀ β (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ∧ monodromy_comparison_condition c (C.θ 3) c₁ p I z := fun {M a 𝒜} L exists_preimage_of_mem_degree_zero => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((optional_basis_element L C).model.ne p hp)
    have b : GaloisRigidEquations (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [GaloisRigidEquations, show (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (right_frame_restriction exists_preimage_of_mem_degree_zero c₁ p)]
      exact ⟨bas.1, fun j => ((norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ constraint_entry_diag pair_eq_code_of_equality
    obtain ⟨e, z, l, r⟩ := filtered_rational_section_of_twist (c := c) uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul L exists_preimage_of_mem_degree_zero hp p0 h (v.self_of_nhds constraint_entry_diag).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := differential_condition_of_modular_data D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, exists_integral_commutator_expansion⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have finite_type_countable_fibre_relations : z (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I) ∈ c.Ω := exists_integral_commutator_expansion.2.1 ▸ v1
  obtain ⟨U, exists_spanning_field_generators, h_arg_7510, den⟩ := analytic_finite_bound_of_metric D 3 _ _ _ three_pos dvd_rfl (def_100 C) c s _ I z c₁ p hp bas exists_integral_commutator_expansion.1 exists_integral_commutator_expansion.2.1 p1 exists_integral_commutator_expansion.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p exists_spanning_field_generators
  obtain ⟨i, ρ', σ, P, wei_121⟩ := analytic_condition_of_trace s c.N ρ (fun a w => D.automorphy_factor_pow_ne_zero_and_continuous (g a) (c.pt (z w))) z _
    (fun a => analytic_at_chart_comp dyadic_quadratic_valuation_bound (analytic_on_complex_ball.P.automorphy_factor_mem cn _) exists_integral_commutator_expansion.1 finite_type_countable_fibre_relations) exists_integral_commutator_expansion.1 (injective_fderiv_frame_comp dyadic_quadratic_valuation_bound (def_100 C) hp p1 exists_integral_commutator_expansion) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (def_100 C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨e, hj⟩ := exists_uniform_theta_exponent cn mult weighted_norm_sq_invariant exists_valuation_comparison_family
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := analytic_growth_bound_of_local_estimates (c₁ := c₁) intermediate_field_analytic_condition_holds dyadic_quadratic_valuation_bound cn analytic_real_estimate tendsto_diagonal_of_uniform (def_100 C) exists_valuation_comparison_family hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, exists_preimage_of_mem_degree_zero, L, local_orbit_comparison⟩ := differential_condition_of_modular_data D q q0
  have f1 := assemble_coefficient_data_congr (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have sta_101 := fun z' (b : monodromy_comparison_condition c (C.θ 3) c₁ p I z') γ => homogeneous_term_weight_congr (W := D.analytic_sequence_of_auxiliary_hypotheses U p) f1
    ((monodromy_comparison_of_two_charts sec uniform_points_of_dehomogenization_2 (def_100 C) hp p1 bas exists_integral_commutator_expansion b).fun_comp fun v => c.cd (arithmeticAction_1 γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := chart_comparison_of_graded_generators (a := fun γ => homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) (assemble_coefficient_data (C.θ 3) g P σ T c₁ n) (mul_vec_affine_eq c γ z) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) exists_preimage_of_mem_degree_zero
    obtain ⟨v, sum_mul_map_sub_sum, wed_100⟩ := exists_summable_local_majorant K J (L _ m0 dvd_rfl) exists_preimage_of_mem_degree_zero local_orbit_comparison p1 h l
    exact sum_mul_map_sub_sum.of_norm_bounded fun γ => (congrArg norm (sta_101 z' b γ).symm).trans_le (wed_100.self_of_nhds γ)) (by
    rw [homogeneous_term_weight_congr (z := mul_vec_affine_eq c 1 z) (z' := z) f1 ((exists_integral_commutator_expansion.1.continuousAt.eventually (c.op.1.mem_nhds finite_type_countable_fibre_relations)).mono fun w h =>
      (congrArg c.cd (analytic_on_complex_ball.P.one_matrix_action _)).trans (c.bij.1 _ h).2), homogeneous_term_weight, if_pos h_arg_7510, assemble_coefficient_data, exists_integral_commutator_expansion.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n wei_121))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) exists_preimage_of_mem_degree_zero
  exact ⟨M, a, s, 𝒜, c₀, I, exists_preimage_of_mem_degree_zero, L M M0 d, p0, b, analytic_germ_comparison_1 K J (L M M0 d) exists_preimage_of_mem_degree_zero local_orbit_comparison p1 uniform_points_of_dehomogenization_2 norm_kronecker_eq_mul hp p0 f1 (analytic_at_assemble_coefficient_data dyadic_quadratic_valuation_bound cn (def_100 C) n)
    fun z' b' => (tsum_congr fun γ : D.norm_kronecker_eq_mul M => sta_101 z' b' γ).trans_ne nz⟩

end finite_scale_index.Z.PadicComplexValuation
