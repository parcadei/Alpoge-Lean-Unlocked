import P.ExistsChartForParameterFiber_M95823
import P.ExistsNonzeroMinorAndLargerVanish_M10970
import P.SpecializeRenameEqAevalMap_M04426
import P.TrdegOfIndependentCoordinatePolynomial_M23844
import P.FieldRangeLeOfRatiosGenerate_M54464

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Complex Filter Topology PolynomialMethods PolynomialMethods.adjoint_mem_and_neg_eigenvalue PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2
open PolynomialMatrix_4 (satisfies_lie_constraints lie_word_bound_condition)
open PolynomialMatrix_4.AnalyticDegreeBounds (degree_bound_const divisor_bound_mono satisfies_lie_constraints_mono lie_constraints_add degree_bound_mul closed_under_const_mul satisfies_lie_constraints_sum lie_constraints_mul lie_constraints_det lie_constraints_adjugate exists_extension_with_inverse_constraints lie_word_list_mono)
open PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6 (GermExpressionBound assemble_coefficient_data sum_sq_norm_inner_matrix_mul_vec_eq IrreducibleChartCriterion)
open PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1 (AnalyticParametrization)

def ind_102 (D : IsHypersurfacePresentation) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : complex_coordinate_condition D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → complex_coordinate_condition D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' PolarizedPeriodData a) ∧ (∀ z ∈ PolarizedPeriodData a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ SiegelGeometry.HomogeneousEliminationData (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (LinearApproximation.Mie_100 J)) z c b, R ≤ b → AnalyticParametrization L z b → lie_word_bound_condition L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    LinearApproximation.lie_word_list_condition (A 6 b) L' ∧ lie_word_bound_condition L' (c + 7) (A 6 b) ∧ (∀ i, satisfies_lie_constraints L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, satisfies_lie_constraints L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure SubspaceDivisorData {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 h_arg_7054 c c', C 𝔉 c → (∀ y, h_arg_7054 y → 𝔉 y) → c ≤ c' → C h_arg_7054 c'
theorem lie_word_bound_mono_1 {J : Type} [Fintype J] [DecidableEq J] {L : List (LinearApproximation.Mie_100 J)} {c b b' : ℕ} (h : lie_word_bound_condition L c b) (l : b ≤ b') : lie_word_bound_condition L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : IsHypersurfacePresentation} {a b r q R Z M c₀ : ℕ} {O : Set (complex_coordinate_condition D.n ℝ)} {ψ : complex_coordinate_condition D.n ℝ → V r}
  {G : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices D.n q} {G' : complex_coordinate_condition D.n ℝ → analytic_polynomial_indices q D.n} {S₀ : InvolutionPreservingRepresentation q} {S₁ : analytic_polynomial_indices q D.n} {φ : V a → V r}

theorem lie_word_bound_of_irreducible_chart (H : IrreducibleChartCriterion) {J : Type} [Fintype J] [DecidableEq J] {L : List (LinearApproximation.Mie_100 J)} {c : ℕ} (B : ContainsSpecialLinear_1 b) (n : D.n ≤ b)
    (no : LinearApproximation.lie_word_list_condition (A 3 b) L) (dot_product_ad_eq : lie_word_bound_condition L c (A 3 b)) {P : (J → ℝ) → transform_compatible D.n ℂ} {y : (J → ℝ) → complex_coordinate_condition D.n ℝ} (w : ∀ i j, satisfies_lie_constraints L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.exi_101 D.y₀ = P t ∧ GermExpressionBound (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ LinearApproximation.lie_word_list_condition (A 6 b) L' ∧ lie_word_bound_condition L' (c + 1) (A 6 b) ∧
      ∀ i, satisfies_lie_constraints L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := AnalyticDifferentiation_6.prime_quotient_substitution_relations H D
  have g_of_lefschetz_and_symmetric_operators := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (sum_sq_norm_inner_matrix_mul_vec_eq (assemble_coefficient_data (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (g_of_lefschetz_and_symmetric_operators t).2
    rw [GermExpressionBound.eq H ((d3 _).1 (g_of_lefschetz_and_symmetric_operators t)) (s t).2, ← k, K.ana_103.2, (d1 v m).2.1]
  have tez_100 : ∀ i j, satisfies_lie_constraints L (A 3 b) fun t => analytic_on_complex_ball.P.exists_computable_bound (D.exi_101 D.y₀) (P t) i j := fun i j => lie_constraints_add (divisor_bound_mono
    (lie_constraints_mul (lie_constraints_mul (P := fun _ => D.exi_101 D.y₀) (fun _ _ => degree_bound_const 0 _) w) (Q := fun _ => D.exi_101 D.y₀) (fun _ _ => degree_bound_const 0 _) i j) (by omega)) (degree_bound_const _ _)
  have eight_mul_sq_le_add_three_cube : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B ((Fintype.card_fin _).trans_le (NumberFieldPolynomials_5.polynomial_sum_range_bound n)) le_rfl
  have le_one_sub_inv_mul : A 3 b ≤ A 4 b := NumberFieldPolynomials_5.level_bound_mono (by decide)
  have iterate_two_pow_le_ack : A 4 b + A 4 b ≤ A 5 b := NumberFieldPolynomials_5.ad B le_rfl le_rfl
  have iterate_ack_le_higher_ack : 16 + A 5 b ≤ A 6 b := NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl
  obtain ⟨L', l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := exists_extension_with_inverse_constraints PolynomialMatrix_4.analytic_function_continuity_condition.modular_matrix_regularity PolynomialMatrix_4.analytic_function_continuity_condition.mv_polynomial_condition_holds_2 (B := A 6 b) (by omega) (by omega) (divisor_bound_mono (lie_constraints_det tez_100) eight_mul_sq_le_add_three_cube)
    (fun t => (g_of_lefschetz_and_symmetric_operators t).1) (lie_word_list_mono no le_one_sub_inv_mul) (lie_word_bound_mono_1 dot_product_ad_eq (by omega))
  refine ⟨L', l1, lie_word_list_mono exi_119 (by omega), exists_affine_fourth_power_repr, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * sum_sq_norm_inner_matrix_mul_vec_eq (assemble_coefficient_data (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact satisfies_lie_constraints_sum _ fun p => closed_under_const_mul _ (divisor_bound_mono (degree_bound_mul exists_square_decomposition_of_quartic (satisfies_lie_constraints_mono l1 (lie_constraints_mul w (lie_constraints_adjugate tez_100) p.1 p.2))) (by omega))
theorem germ_expression_bound_of_lie_filtration {y} {g : analytic_polynomial_indices D.n q} (m : y ∈ D.X) (f : BoundedLieFiltration D S₀ S₁ y g) : GermExpressionBound (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.exi_101 y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, analytic_on_complex_ball.P.projection_projection_eq_inter m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : IrreducibleChartCriterion) (ho : RationalBoxApproximation.analytic_differential_condition_7) (exists_simultaneous_valuation_decomposition : analytic_field_condition) (affine_lie_morphism_of_torsion_fixed : normalized_weight_valuation_condition) (un : parabolic_automorphism_condition_1) (no : intermediate_field_place_condition_5) (permuted_coordinate_valuation_gap : adjoint_mem_and_neg_eigenvalue.theta_locus_cardinality_criterion) (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound)
  {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : GradedGeneratorBounds ζ F) (g : TranslatedThresholdFamily D b)
include H ho exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap exists_uniform_lattice_bound_1 M0 lie_word_functional_list bs o g
section
variable (l : b ≤ R) (int_109 : A 9 (F^[2] R) ≤ Z) (ac : MultiplicativeBifiltration D M θ ζ b O ψ) (fr : DifferentialGeneratingSystem D M b O ψ G G' S₀ S₁)
include l int_109 ac fr
theorem one_le_valuation_of_integral_ratios (c : OppositeUnipotentFactorization ζ R 1000 φ) (mp : Set.MapsTo φ (BoundedMatrixComparison 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.norm_kronecker_eq_mul M, ind_102 D θ Z fun x => 𝔉 (arithmeticAction_1 γ x)) ∧ ∀ x ∈ GeneratedFunctionAlgebra a, ∃ w ∈ O, 𝔉 w ∧ derivation_order_submodule (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.matrix_reduction_of_auxiliary_bounds D
  have ana_103 := c.1.ana_103
  have minor_function_space : ContainsSpecialLinear_1 R := le_trans g.cont_diff_at_smul_fderiv_apply.1 l
  have gp : ∀ k, ∀ x ∈ BoundedMatrixComparison 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    exists_simultaneous_valuation_decomposition s ζ F R o minor_function_space a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (ana_103 x u) k) (c.1.integral_projection_criterion k)
  have irreducibility_valuation_extension_condition : R ≤ F^[2] R := iterate_le_succ_level o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp irreducibility_valuation_extension_condition int_109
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
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (translated_threshold_of_le g (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) p (n0.trans (Nat.cast_le.2 (NumberFieldPolynomials_5.level_bound_mono (by decide)))) padic_value_prime_zpow
    (fun j => (hT j).1) dyadic_quadratic_valuation_bound fl
  obtain ⟨Γ, h_loc_15551, hΓ⟩ := fr.exists_congruent_lift_of_small_coordinates
  rw [NumberFieldPolynomials_5.iterate_bound_add] at hn
  obtain ⟨ι₀, h₀⟩ := ac.exists_rational_intertwiner_of_weight_vanishing
  have even_theta_relations_valuation_condition : S ≤ Z := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans int_109
  refine ⟨(· ∈ y '' PolarizedPeriodData a), fun δ hδ => ?_, fun x u => ?_⟩
  · have weighted_projectors_mul_inverse : real_matrix_condition D.L D.y₀ δ⁻¹ := (((finite_scale_index.L.canonical_heights D M).1 _).1 (inv_mem hδ)).1
    have mem_span_variables_of_constant_coeff_zero := fun z (u : z ∈ PolarizedPeriodData a) => p.2.1 (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))
    refine ⟨a, (degree_factor.trans irreducibility_valuation_extension_condition).trans even_theta_relations_valuation_condition, fun z => arithmeticAction_1 δ⁻¹ (y z), fun z i => f (eval_product_coeff_relation z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (arithmeticAction_1 δ⁻¹) k).trans (AbsoluteValueDerivatives.bilinear_operation_bound δ x)⟩, fun z u => ⟨local_approximation_bound.aeval_mem_valuation_subring_2 weighted_projectors_mul_inverse (mem_span_variables_of_constant_coeff_zero z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((mul_le_small_rpow.1 _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))).comp (analytic_at_product_coeff z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb exists_common_pullback_ring dot_product_ad_eq => ?_⟩
    · obtain ⟨χ, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ weighted_projectors_mul_inverse)).2.1
      exact analytic_at_comp_chart K p (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u)) (g := fun x => D.co D.y₀ (arithmeticAction_1 δ⁻¹ x) i) ⟨χ, shifted_commutator_sandwich_eq_zero _ ⟨_, mem_span_variables_of_constant_coeff_zero z u, rfl⟩, eventually_mem_nhdsWithin.mono mul_106⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (mem_span_variables_of_constant_coeff_zero z u) _ (local_approximation_bound.aeval_mem_valuation_subring_2 weighted_projectors_mul_inverse (mem_span_variables_of_constant_coeff_zero z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (uniform_arithmetic_bounds u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((eventually_ne_of_injective_fderiv (ana_103 _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))).differentiableAt (im _ (maps_to_bounded_matrix_comparison (uniform_arithmetic_bounds u))) (φ (eval_product_coeff_relation z))).and
        (nhdsWithin_le_nhds (is_open_weighted_columns.mem_nhds (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, AbsoluteValueDerivatives.inj _ h, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds u))).2]
    · have RootCorootAxioms := even_theta_relations_valuation_condition.trans hb
      obtain ⟨L₁, l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi⟩ := AnalyticPolynomialMaps_1.exists_quartic_duplication_matrix PolynomialMatrix_4.analytic_function_continuity_condition.modular_matrix_regularity PolynomialMatrix_4.analytic_function_continuity_condition.lie_word_bound_of_extension PolynomialMatrix_4.analytic_function_continuity_condition.mv_polynomial_condition_holds_2 exists_uniform_lattice_bound_1 exists_common_pullback_ring (lie_word_bound_mono_1 dot_product_ad_eq (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl))
        le_rfl (κ := scaled_mul_mem_filtration D.L ℂ) (le_trans B RootCorootAxioms) ((mem_theta_addition_law_iff.trans irreducibility_valuation_extension_condition).trans RootCorootAxioms) (mul_le_small_rpow.mono (irreducibility_valuation_extension_condition.trans RootCorootAxioms) subset_rfl)
        (fun i => (integral_projection_criterion i).mono (irreducibility_valuation_extension_condition.trans RootCorootAxioms) subset_rfl fun _ _ => rfl) (AnalyticPolynomialMaps_1.analytic_matrix_bounds_mono_2 dyadic_quadratic_valuation_bound (int_109.trans hb))
        (analytic_projection_coordinate_bound K p (fun z u => (e z u).1) fr mul_le_small_rpow hψ (((NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition)) (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)).trans int_109).trans hb))
        (finite_scale_index.L.killing_det_ne_zero D.mem) fun i k => ((PadicComplexValuation.flat_step_of_bounded_projectors (u := fun z => ψ (y z)) (h_loc_15551 i k) fun t => PadicComplexValuation.weight_parity_of_finite_steps ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (coordinate_weight_family.trans RootCorootAxioms))).congr fun z u => congrFun₂ (hΓ _ (e z (affine_height_le_of_pullback_vanishes u)).1) i k
      obtain ⟨L', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := lie_word_bound_of_irreducible_chart H (le_trans B RootCorootAxioms) (scale_cutoff_1.trans RootCorootAxioms) exists_square_decomposition_of_quartic exi_119 (P := fun t => analytic_on_complex_ball.local_parameter D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => arithmeticAction_1 δ⁻¹ (y (z t))) (fun i j => divisor_bound_mono (lie_constraints_mul (P := fun _ => analytic_on_complex_ball.local_parameter D δ⁻¹) (fun _ _ => degree_bound_const 0 _)
          (lie_constraints_mul count_le_succ_height_mul_pi (Q := fun _ => S₁) fun _ _ => degree_bound_const 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (uniform_arithmetic_bounds (exists_common_pullback_ring.uniform_arithmetic_bounds t))).1], (germ_expression_bound_of_lie_filtration (mem_span_variables_of_constant_coeff_zero _ (exists_common_pullback_ring.uniform_arithmetic_bounds t)) (fl _ (uniform_arithmetic_bounds (exists_common_pullback_ring.uniform_arithmetic_bounds t)))).trdeg_of_independent_coordinate_polynomials
          (analytic_on_complex_ball.P.local_parameter_action_1 weighted_projectors_mul_inverse).1 ((analytic_on_complex_ball.P.local_parameter_action_1 weighted_projectors_mul_inverse).2.2 _ (mem_span_variables_of_constant_coeff_zero _ (exists_common_pullback_ring.uniform_arithmetic_bounds t)))⟩
      exact ⟨L', fun u m => shifted_commutator_sandwich_eq_zero u (l1 u m), mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun i => divisor_bound_mono (satisfies_lie_constraints_mono shifted_commutator_sandwich_eq_zero (exists_affine_fourth_power_repr _)) (NumberFieldPolynomials_5.level_bound_mono (by decide)), scaled_product_le_scaled_sq⟩
  · obtain ⟨z, hz, rfl⟩ := exists_lift_in_vertical_strip u
    have analytic_action_of_algebraic_data : z ∈ PolarizedPeriodData a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, mem_succ_of_bounded_iteration, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := permuted_coordinate_valuation_gap D _ a N (translated_threshold_of_le g (NumberFieldPolynomials_5.polynomial_sum_range_bound coordinate_weight_family)) (lie_index_condition_mono padic_value_prime_zpow (NumberFieldPolynomials_5.level_bound_mono (by decide))) zero_free_polydisc_iff_ring_bifiltration (fun j => (z j).im) (fun j => (hz j).2) x hx mem_succ_of_bounded_iteration _ tr
    rw [NumberFieldPolynomials_5.iterate_bound_add] at this
    exact ⟨y z, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds analytic_action_of_algebraic_data))).1, ⟨z, analytic_action_of_algebraic_data, rfl⟩, this, (e z (affine_height_le_of_pullback_vanishes (uniform_arithmetic_bounds analytic_action_of_algebraic_data))).2⟩

theorem exists_chart_for_parameter_fiber {C} (cl : SubspaceDivisorData C) (ce : ∀ 𝔉, ind_102 D θ Z 𝔉 → C 𝔉 c₀) (commuting_span_involution_bound : AuxiliaryPolynomialBounds ζ R (Set.univ : Set (V r)) (theta_family_condition ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.norm_kronecker_eq_mul M, C (fun x => 𝔉 (arithmeticAction_1 γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ x) ∧ derivation_order_submodule (A 8 (F^[2] R)) (arithmeticAction_1 γ x) := by
  obtain ⟨N, hN, a, φ, c, commuting_span_involution_bound⟩ := commuting_span_involution_bound
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.norm_kronecker_eq_mul M, C (fun x => 𝔉 (arithmeticAction_1 γ x)) c₀) ∧
      ∀ x ∈ GeneratedFunctionAlgebra (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ derivation_order_submodule (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ GeneratedFunctionAlgebra (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ BoundedMatrixComparison 1000 (a i) := generated_algebra_subset_bounded_comparison (by norm_num) u
      exact (one_le_valuation_of_integral_ratios H ho exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap exists_uniform_lattice_bound_1 M0 lie_word_functional_list bs o g l int_109 ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := commuting_span_involution_bound (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_loc_2249, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_loc_2249 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem exists_ring_model_of_galois_rat_func (ce : analytic_polynomial_system_condition) (sg : trace_ratio_polynomial_relation_condition) (al : GradedAnalyticSystem D M θ ζ b) {C} (cc : SubspaceDivisorData C) (int_109 : derivation_finset_prod (mem_succ_of_bounded_iteration F) b ≤ Z) (hc : ∀ 𝔉, ind_102 D θ Z 𝔉 → C 𝔉 c₀) :
    C (ReductionCompatible D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, commuting_span_involution_bound, h⟩ := al
  have B := g.cont_diff_at_smul_fderiv_apply.1
  have l : b ≤ F^[115 * b] b := iterate_le_succ_level o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) b := by
    have blm_100 : b + b ≤ mem_succ_of_bounded_iteration F b := ((NumberFieldPolynomials_5.ad B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)).trans (o.transfer_invariant_valuation_predicate.le b)).trans (iterate_le_succ_level o (j := 1) (k := 99) (by decide) b)
    have evr_100 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (NumberFieldPolynomials_5.level_bound_mono (k := 9 + 9) (by decide)).trans (NumberFieldPolynomials_5.iterate_bound_add.ge.trans ((o.transfer_invariant_valuation_predicate.le _).trans (o.transfer_invariant_valuation_predicate.mono (o.transfer_invariant_valuation_predicate.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, PolynomialMethods.derivation_finset_prod]
    generalize mem_succ_of_bounded_iteration F b = t at blm_100
    rw [mem_succ_of_bounded_iteration, ← Function.iterate_mul]
    exact iterate_le_succ_level o (by omega) b
  have cl : ∀ r ≤ b, AuxiliaryPolynomialBounds ζ (F^[115 * b] b) (Set.univ : Set (V r)) (theta_family_condition ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (iterate_le_succ_level o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans int_109
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.norm_kronecker_eq_mul M, C (fun x => 𝔉 (arithmeticAction_1 γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.norm_kronecker_eq_mul M, 𝔉 (arithmeticAction_1 γ x) ∧ derivation_order_submodule (A 8 (F^[2] R)) (arithmeticAction_1 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    exists_chart_for_parameter_fiber H ho exists_simultaneous_valuation_decomposition affine_lie_morphism_of_torsion_fixed un no permuted_coordinate_valuation_gap exists_uniform_lattice_bound_1 M0 lie_word_functional_list bs o g l ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have irreducibility_valuation_extension_condition : R ≤ F^[2] R := iterate_le_succ_level o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' irreducibility_valuation_extension_condition
  have coordinate_weight_family : b ≤ A 8 S := NumberFieldPolynomials_5.polynomial_sum_range_bound (l.trans irreducibility_valuation_extension_condition)
  have analytic_section_polynomial_bound : ContainsSpecialLinear_1 (A 8 S) := le_trans B coordinate_weight_family
  have h_ne_zero_678 := g.cont_diff_at_smul_fderiv_apply.2.1.trans coordinate_weight_family
  obtain ⟨Γ, extend_with_witnesses, G2⟩ := AnalyticCoordinates.exists_bounded_orbit_finset D.n (AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[10] (A 2 (A 8 S)))
  have h_ne_zero_969 : Γ.card ≤ Z := (extend_with_witnesses.trans (AbsoluteValueDerivatives.matrix_reduction_of_auxiliary_bounds ((NumberFieldPolynomials_5.polynomial_sum_range_bound h_ne_zero_678).trans (AckermannBounds_1.le_iterate_bounded_step 10 _)))).trans ((Function.iterate_add_apply AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic 2 10 _).ge.trans
    ((AckermannBounds_1.special_linear_small_rank (analytic_section_polynomial_bound.trans (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (by decide)).trans ((NumberFieldPolynomials_5.iterate_bound_add.trans NumberFieldPolynomials_5.iterate_bound_add).le.trans ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans L))))
  have is_regular_within_at : R ≤ Z := (NumberFieldPolynomials_5.polynomial_sum_range_bound irreducibility_valuation_extension_condition).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.norm_kronecker_eq_mul M)) (fun γ x => ∃ O, 𝔉 O (arithmeticAction_1 γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans is_regular_within_at))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans h_ne_zero_969))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := commuting_span_involution_bound x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (AbsoluteValueDerivatives.small sg analytic_section_polynomial_bound h_ne_zero_678 (quadratic_form_le_of_wronskian_bound p1 coordinate_weight_family) (((finite_scale_index.L.canonical_heights D M).1 _).1 hγ).1 (compatible_valuation_family_antitone p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 coordinate_weight_family))) p'), hγ⟩⟩, _, p⟩
end
end ArithmeticAlgebra.C
