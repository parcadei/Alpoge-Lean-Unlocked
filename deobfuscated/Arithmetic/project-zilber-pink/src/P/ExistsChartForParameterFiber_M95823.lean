import P.DifferentialAnticommutesWithAction_M59695

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : IsHypersurfacePresentation} {a b r q m M R R' : ℕ} {y : V a → complex_coordinate_condition D.n ℝ} {T : Fin a → matrix_transformation_group D.n} {O : Set (complex_coordinate_condition D.n ℝ)} {ψ : complex_coordinate_condition D.n ℝ → V r}
  {G : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices D.n q} {G' : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices q D.n} {S₀ : InvolutionPreservingRepresentation q} {S₁ : analytic_polynomial_indices q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem analytic_at_comp_chart (c : holds_after_finite_extension.HomogeneousConePresentation D) (p : EquivariantAnalyticProjection M y T) {z : V a} (u : z ∈ WeightedColumnData 1 a) {g : complex_coordinate_condition D.n ℝ → ℂ} (h : analytic_matrix_data.analytic_at_point D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := analytic_at_cone_coordinates c ((is_open_weighted_columns.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem homogeneous_orbit_approximation_bound (c : holds_after_finite_extension.HomogeneousConePresentation D) (p : EquivariantAnalyticProjection M y T) (e : ∀ z ∈ WeightedColumnData 1 a, y z ∈ O) (fr : DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (analytic_on_complex_ball.local_parameter D (T j) - 1) ^ 3 = 0 ∧ Adj_101 R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (transfer_invariant_valuation_predicate : ∀ z ∈ WeightedColumnData (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → exists_uniform_valuation_bound_of_is_algebraic b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    dist_le_of_observable_family_close R (fun z => G (y z)) (fun z => G' (y z)) fun j => analytic_on_complex_ball.local_parameter D (T j) where
  dim := d
  ana_103 i k := ⟨fun z u => analytic_at_comp_chart c p (affine_height_le_of_pullback_vanishes u) (fr.integral_of_derivation_valuation_bounds.2 _ (e z (affine_height_le_of_pullback_vanishes u)) i k).1, fun z u => analytic_at_comp_chart c p (affine_height_le_of_pullback_vanishes u) (fr.integral_of_derivation_valuation_bounds.2 _ (e z (affine_height_le_of_pullback_vanishes u)) i k).2⟩
  exists_universal_support_polynomial j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  eve_101 z u := ⟨(fr.fl _ (e z (affine_height_le_of_pullback_vanishes u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (affine_height_le_of_pullback_vanishes u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (affine_height_le_of_pullback_vanishes u))⟩
  transfer_invariant_valuation_predicate z u v i k := (fr.transfer_invariant_valuation_predicate _ (e z (affine_height_le_of_pullback_vanishes u)) i k).imp (·.trans (transfer_invariant_valuation_predicate z u v)) (·.trans (transfer_invariant_valuation_predicate z u v))

theorem analytic_projection_coordinate_bound (c : holds_after_finite_extension.HomogeneousConePresentation D) (p : EquivariantAnalyticProjection M y T) (e : ∀ z ∈ WeightedColumnData 1 a, y z ∈ O) (fr : DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁) (mul_le_small_rpow : GeometricallyPrimeLinearPresentation R (BoundedMatrixComparison 1000 a) f)
    (hι : ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ k, ψ (y z) k = f (eval_product_coeff_relation z) (ι k)) (l : 1 + R + b ≤ R') :
    DerivationEmbeddingInvariance R' (fun z => Fin.append (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.aev_100
  refine ⟨fun z => ∑ t, (2 * π * I * (eval_product_coeff_relation z j * fderiv ℂ f (eval_product_coeff_relation z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (PadicComplexValuation.pol_100 (u := fun t z => 2 * π * I * (eval_product_coeff_relation z j * fderiv ℂ f (eval_product_coeff_relation z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((PadicComplexValuation.weight_parity_of_finite_steps (g := (eval_product_coeff_relation · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z) j).symm⟩).mul
      (((mul_le_small_rpow.2 (ι t) j).pull maps_to_bounded_matrix_comparison).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z) i).symm⟩)).coeff_mul_sub_extremes_mem _).mul
      (PadicComplexValuation.flat_step_of_bounded_projectors (u := fun z => ψ (y z)) (d t i k) fun s => PadicComplexValuation.weight_parity_of_finite_steps ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (eval_product_coeff_relation z)) (eval_product_coeff_relation z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ WeightedColumnData (3 / 4) a :=
      n.continuousAt.eventually (is_open_weighted_columns.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have shifted_commutator_sandwich_eq_zero := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (affine_height_le_of_pullback_vanishes v)) ((p.2.2.1 z (affine_height_le_of_pullback_vanishes u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (eval_product_coeff_relation z j * fderiv ℂ f (eval_product_coeff_relation z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (eval_product_coeff_relation (z + w • Pi.single j 1))) (fderiv ℂ f (eval_product_coeff_relation z) (differential_anticommutes_with_action z (Pi.single j 1))) 0 :=
        ((mul_le_small_rpow.1 _ (maps_to_bounded_matrix_comparison u)).differentiableAt.hasFDerivAt.comp z (has_deriv_at_product_coordinate z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [differential_single, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at shifted_commutator_sandwich_eq_zero
    exact (HasDerivAt.deriv ((analytic_at_comp_chart c p (affine_height_le_of_pullback_vanishes u) (fr.integral_of_derivation_valuation_bounds.2 _ (e z (affine_height_le_of_pullback_vanishes u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans shifted_commutator_sandwich_eq_zero

section
variable (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (exists_simultaneous_valuation_decomposition : analytic_field_condition) (affine_lie_morphism_of_torsion_fixed : normalized_weight_valuation_condition) (un : parabolic_automorphism_condition_1) (no : intermediate_field_place_condition_5) (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) (scaled_matrix_product_expansion : analytic_continuation_property) (cn : intermediate_field_ideal_condition)
  {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : GradedGeneratorBounds ζ F) (g : TranslatedThresholdFamily D b) (l : b ≤ R) (ac : MultiplicativeBifiltration D M θ ζ b O ψ) (fr : DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁)
include o in
theorem iterate_le_succ_level {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (o.transfer_invariant_valuation_predicate.le x)) h x
include matrix_reduction_of_auxiliary_bounds exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap scaled_matrix_product_expansion cn M0 lie_word_functional_list bs o g l ac fr

theorem one_le_valuation_of_integral_ratios (c : OppositeUnipotentFactorization ζ R 1000 φ) (mp : Set.MapsTo φ (BoundedMatrixComparison 1000 a) (ψ '' O)) :
    ∃ 𝔉, PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 (fun δ e => exists_ring_maps_with_nilpotent_images (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ GeneratedFunctionAlgebra a, ∃ w ∈ O, 𝔉 w ∧ derivation_order_submodule (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have ana_103 := c.1.ana_103
  have minor_function_space : ContainsSpecialLinear_1 R := le_trans g.cont_diff_at_smul_fderiv_apply.1 l
  have gp : ∀ k, ∀ x ∈ BoundedMatrixComparison 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    exists_simultaneous_valuation_decomposition s ζ F R o minor_function_space a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (ana_103 x u) k) (c.1.integral_projection_criterion k)
  have irreducibility_valuation_extension_condition : R ≤ F^[2] R := iterate_le_succ_level o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp irreducibility_valuation_extension_condition
  obtain ⟨⟨degree_factor, -, m, mem_theta_addition_law_iff, f, mul_le_small_rpow, integral_projection_criterion, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ContainsSpecialLinear_1 S := le_trans minor_function_space irreducibility_valuation_extension_condition
  have coordinate_weight_family := l.trans irreducibility_valuation_extension_condition
  have scale_cutoff_1 := g.cont_diff_at_smul_fderiv_apply.2.1.trans coordinate_weight_family
  have def_101 : (1 : V a) ∈ GeneratedFunctionAlgebra a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (generated_algebra_subset_bounded_comparison (by norm_num) def_101)
  obtain ⟨γ, hγ, h_loc_10932⟩ := ac.mab_100 y₀ u₀
  obtain ⟨y, T, p, frame_residual, e⟩ := affine_lie_morphism_of_torsion_fixed D M κ θ 𝒯 M0 lie_word_functional_list bs s ζ b r O ψ a φ ac ana_103 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (generated_algebra_subset_bounded_comparison (by norm_num) def_101)
    have := sum_power_bound (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (j := 0) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl)) (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact frame_residual ▸ h_loc_10932.trans this
  obtain ⟨N, padic_value_prime_zpow, hT, gy⟩ := un D M (A 3 S) a y T (translated_threshold_of_le g (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (degree_factor.trans irreducibility_valuation_extension_condition)) p n0
  rw [NumberFieldPolynomials_5.iterate_bound_add] at padic_value_prime_zpow hT gy
  have hψ : ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ k, ψ (y z) k = f (eval_product_coeff_relation z) (ι k) := fun z u k => (congrFun (e z (affine_height_le_of_pullback_vanishes u)).2 k).trans (hι k _ (maps_to_bounded_matrix_comparison u))
  have dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => analytic_on_complex_ball.local_parameter D (T j) :=
    homogeneous_orbit_approximation_bound K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ exponential_sub_one_cube_eq_zero (padic_value_prime_zpow.2.2 j j j).2, quadratic_form_le_of_wronskian_bound (hT j).2 (NumberFieldPolynomials_5.level_bound_mono (by decide))⟩)
      ⟨NumberFieldPolynomials_5.polynomial_sum_range_bound (degree_factor.trans irreducibility_valuation_extension_condition), NumberFieldPolynomials_5.polynomial_sum_range_bound scale_cutoff_1, NumberFieldPolynomials_5.polynomial_sum_range_bound (fr.integral_of_derivation_valuation_bounds.1.trans coordinate_weight_family)⟩ fun z u v =>
      sum_power_bound (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => im_add_one_nonneg u j) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
        ((gy z u).trans (polynomial_growth_le_exponential u v (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.level_bound_mono (by decide)) (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl)) (NumberFieldPolynomials_5.level_bound_mono (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (affine_height_le_of_pullback_vanishes u)).2 ▸
          exponential_bound_of_coefficient_estimate u (gp k _ (eval_product_mem_comparison u)) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition)))
        (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl)) (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family) (NumberFieldPolynomials_5.level_bound_mono (by decide)))
  have fl : ∀ z ∈ WeightedColumnData (3 / 4) a, BoundedLieFiltration D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (affine_height_le_of_pullback_vanishes u)).1).2
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (translated_threshold_of_le g (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) p (n0.trans (Nat.cast_le.2 (NumberFieldPolynomials_5.level_bound_mono (by decide)))) padic_value_prime_zpow
    (fun j => (hT j).1) dyadic_quadratic_valuation_bound fl
  obtain ⟨Γ, h_loc_15551, hΓ⟩ := fr.exists_congruent_lift_of_small_coordinates
  have cl := scaled_matrix_product_expansion s ζ (A 9 S) a D.n q m f _ _ _ (scaled_mul_mem_filtration D.L ℂ) (NumberFieldPolynomials_5.exi_138 B) (NumberFieldPolynomials_5.polynomial_sum_range_bound (mem_theta_addition_law_iff.trans irreducibility_valuation_extension_condition)) (mul_le_small_rpow.mono (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition) subset_rfl)
    (fun i => (integral_projection_criterion i).mono (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition) subset_rfl fun _ _ => rfl) dyadic_quadratic_valuation_bound
    (analytic_projection_coordinate_bound K p (fun z u => (e z u).1) fr mul_le_small_rpow hψ (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition)) (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family))) (finite_scale_index.L.killing_det_ne_zero D.mem)
    fun i k => ((PadicComplexValuation.flat_step_of_bounded_projectors (u := fun z => ψ (y z)) (h_loc_15551 i k) fun t => PadicComplexValuation.weight_parity_of_finite_steps ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family))).congr fun z u => congrFun₂ (hΓ _ (e z (affine_height_le_of_pullback_vanishes u)).1) i k
  rw [NumberFieldPolynomials_5.iterate_bound_add] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.exists_rational_intertwiner_of_weight_vanishing
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (eval_product_coeff_relation z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (NumberFieldPolynomials_5.exi_138 B) (NumberFieldPolynomials_5.polynomial_sum_range_bound scale_cutoff_1) p
    (fun z u => (mul_le_small_rpow.1 _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))).comp (analytic_at_product_coeff z)) (fun i k => (dyadic_quadratic_valuation_bound.ana_103 i k).1.mono uniform_arithmetic_bounds) (fun z u => ⟨?_, fl z (uniform_arithmetic_bounds u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (uniform_arithmetic_bounds u) _))⟩
  · refine ((eventually_ne_of_injective_fderiv (ana_103 _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))).differentiableAt (im _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))) (φ (eval_product_coeff_relation z))).and
      (nhdsWithin_le_nhds (is_open_weighted_columns.mem_nhds (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))).2]
  · obtain ⟨z, hz, rfl⟩ := exists_lift_in_vertical_strip u
    have analytic_action_of_algebraic_data : z ∈ PolarizedPeriodData a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, mem_succ_of_bounded_iteration, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := permuted_coordinate_valuation_gap D _ a N (translated_threshold_of_le g (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) (lie_index_condition_mono padic_value_prime_zpow (NumberFieldPolynomials_5.level_bound_mono (by decide))) zero_free_polydisc_iff_ring_bifiltration (fun j => (z j).im) (fun j => (hz j).2) x hx mem_succ_of_bounded_iteration _ tr
    rw [NumberFieldPolynomials_5.iterate_bound_add] at this
    exact ⟨y z, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds analytic_action_of_algebraic_data))).1, ⟨z, analytic_action_of_algebraic_data, rfl⟩, this, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds analytic_action_of_algebraic_data))).2⟩

theorem exists_chart_for_parameter_fiber (commuting_span_involution_bound : AuxiliaryPolynomialBounds ζ R (Set.univ : Set (V r)) (theta_family_condition ζ b)) :
    ∃ 𝔉, PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 (fun δ e => R * exists_ring_maps_with_nilpotent_images (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ x) ∧ derivation_order_submodule (A 8 (F^[2] R)) (arithmeticAction_1 γ x) := by
  obtain ⟨N, hN, a, φ, c, commuting_span_involution_bound⟩ := commuting_span_involution_bound
  have : ∀ i, ∃ 𝔉, PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 (fun δ e => exists_ring_maps_with_nilpotent_images (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ GeneratedFunctionAlgebra (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ derivation_order_submodule (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ GeneratedFunctionAlgebra (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ BoundedMatrixComparison 1000 (a i) := generated_algebra_subset_bounded_comparison (by norm_num) u
      exact (one_le_valuation_of_integral_ratios matrix_reduction_of_auxiliary_bounds exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap scaled_matrix_product_expansion cn M0 lie_word_functional_list bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, polynomial_complexity_empty, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, coordinate_complexity_exists_finite h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := commuting_span_involution_bound (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_loc_2249, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_loc_2249 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (ce : analytic_polynomial_system_condition) (exists_simultaneous_valuation_decomposition : analytic_field_condition) (affine_lie_morphism_of_torsion_fixed : normalized_weight_valuation_condition) (un : parabolic_automorphism_condition_1) (no : intermediate_field_place_condition_5) (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) (scaled_matrix_product_expansion : analytic_continuation_property) (cn : intermediate_field_ideal_condition) (pow_100 : analytic_continuation_hypothesis_3) : polynomial_filtration_condition_2 := by
  intro D M κ _ θ 𝒯 M0 lie_word_functional_list bs s ζ F b o g ⟨𝒪, n, commuting_span_involution_bound, h⟩ P sp
  have B := g.cont_diff_at_smul_fderiv_apply.1
  have l : b ≤ F^[115 * b] b := iterate_le_succ_level o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) b := by
    have blm_100 : b + b ≤ mem_succ_of_bounded_iteration F b := ((NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)).trans (o.transfer_invariant_valuation_predicate.le b)).trans (iterate_le_succ_level o (j := 1) (k := 99) (by decide) b)
    have evr_100 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (NumberFieldPolynomials_5.level_bound_mono (k := 9 + 9) (by decide)).trans (NumberFieldPolynomials_5.iterate_bound_add.ge.trans ((o.transfer_invariant_valuation_predicate.le _).trans (o.transfer_invariant_valuation_predicate.mono (o.transfer_invariant_valuation_predicate.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, derivation_finset_prod]
    generalize mem_succ_of_bounded_iteration F b = t at blm_100
    rw [mem_succ_of_bounded_iteration, ← Function.iterate_mul]
    exact iterate_le_succ_level o (by omega) b
  have cl : ∀ r ≤ b, AuxiliaryPolynomialBounds ζ (F^[115 * b] b) (Set.univ : Set (V r)) (theta_family_condition ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (iterate_le_succ_level o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, PolynomialMethods.F.coordinate_polynomial_complexity D θ 𝔉 (fun δ e => R * exists_ring_maps_with_nilpotent_images (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ x) ∧ derivation_order_submodule (A 8 (F^[2] R)) (arithmeticAction_1 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    exists_chart_for_parameter_fiber matrix_reduction_of_auxiliary_bounds exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap scaled_matrix_product_expansion cn M0 lie_word_functional_list bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have irreducibility_valuation_extension_condition : R ≤ F^[2] R := iterate_le_succ_level o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' irreducibility_valuation_extension_condition
  have coordinate_weight_family : b ≤ A 8 S := NumberFieldPolynomials_5.polynomial_sum_range_bound (l.trans irreducibility_valuation_extension_condition)
  refine coordinate_complexity_transfer (pow_100 D M κ θ 𝒯 M0 lie_word_functional_list bs (A 8 S) _ _ P (le_trans B coordinate_weight_family) (g.cont_diff_at_smul_fderiv_apply.2.1.trans coordinate_weight_family) (quadratic_form_le_of_wronskian_bound sp coordinate_weight_family) (fun x u => ?_)
    (coordinate_complexity_exists_finite k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => compatible_valuation_family_antitone u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 coordinate_weight_family))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := commuting_span_involution_bound x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ exists_ring_maps_with_nilpotent_images j (δ + e + derivation_finset_prod (mem_succ_of_bounded_iteration F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (valuation_refinement_mono_2 (j := 0) j.zero_le)
    exact (refinement_mul (t _ _ (NumberFieldPolynomials_5.iterate_bound_add.le.trans (NumberFieldPolynomials_5.level_bound_mono (by decide)))) (refinement_mul (t _ _ (NumberFieldPolynomials_5.polynomial_sum_range_bound (l.trans irreducibility_valuation_extension_condition))) (refinement_mul (t _ _ (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition))
      (valuation_refinement_mono_1 _ (Nat.add_le_add_left L _))))).trans (valuation_refinement_mono_2 (by omega))

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2
