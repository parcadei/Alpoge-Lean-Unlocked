import P.AevalPreservesCongruence_M39554
import P.ExistsUniformTraceBound_M78622

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.AnalyticPolynomial_2
open finite_scale_index PolynomialMethods.K PolynomialMethods.U.CoordinateComplexityBounds IntegralExtensionTheory PolynomialSpan_4 U.Pol_101 MvPolynomial
attribute [local irreducible] A

theorem zero_free_polydisc_iff_ring_bifiltration {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : ZeroFreePolydisc x P) (l : x ≤ y) : ZeroFreePolydisc y P := ⟨p.1.trans l, fun i => dependent_mono_1 (p.2 i) l⟩
section
variable {D : IsHypersurfacePresentation} {M k r j N m c : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (matrix_transformation_group D.n)}
theorem graded_family_homogeneous_bound (g2 : bounded_automorphy_transfer_1) (homogeneous_bound_of_uniqueness : number_field_absolute_value_comparison) (sum_mul_vec_smul : is_regular_within_at) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R) {ι : Type} {_ : Fintype ι} {Z : complex_coordinate_condition D.n ℝ → ι → ℂ}
    {η : complex_coordinate_condition D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {scale_eq_1 : Fin r' → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {θ' : Fin n → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {h_arg_11094 a ζ ζ₁}
    (d1 : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) (joint_value_condition D.X η Z)) (ch : HomogeneousConePresentation D η scale_eq_1 h_arg_11094 1 l a) (ite_101 : PositiveTraceInvolution D.X η fun y => exists_ball_eventually_regular a (η y)) (ite_102 : PositiveTraceInvolution D.X Z h_arg_11094) (x : holds_after_finite_extension.HomogeneousConePresentation D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ weighted_adjoint_sum_eq_basis_sum x.Ω (fun v => η (x.pt v)) ∧ subfield_analytic_condition x.Ω fun v => η (x.pt v))
    (d2 : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) (· ∈ PeriodGrowthBounds D.X fun y => exists_ball_eventually_regular a (η y))) (n1 : m ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) (power_growth_estimate_of_le_pow : Fintype.card ι ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20)
    (polynomial_bound_by_sixth_power : l ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) (mG : BoundedFormSystem D.L D.y₀ scale_eq_1 Γ ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) ζ) (f : Fin n ≃ ι) (curve_point_bound_of_auxiliary_bounds : BoundedFormSystem D.L D.y₀ θ' (D.norm_kronecker_eq_mul M) ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) ζ₁)
    (valuation_extension_of_approximation : ∀ y ∈ D.X, con_100 D.L D.y₀ θ' {y} = PeriodGrowthBounds {y} fun x => Z x ∘ f) : LieFactorIsomorphism D.L D.y₀ scale_eq_1 Γ M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40) := by
  have e1 : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 25 := (specializes_of_normalized_monomials g b 20 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have e2 : A 90 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 25) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 35 := (specializes_of_normalized_monomials g b 25 10 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have spe_100 : A 9 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 35) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 36 := (specializes_of_normalized_monomials g b 35 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have finite_prime_condition_of_max_valuation_diff : A 20 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 36) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 39 := (specializes_of_normalized_monomials g b 36 3 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have integral_polynomial_hypothesis_of_aux_conditions : A 9 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 39) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40 := (specializes_of_normalized_monomials g b 39 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) m 20 := ⟨n1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card ι) 20 := ⟨power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) l 20 := ⟨polynomial_bound_by_sixth_power⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, deformed_anticommutator⟩ := theta_analytic_estimate x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 ite_101 ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 25) (o097893 _ _ _) (o097893 _ _ _) (o097893 _ _ _)
    (P.expression_bound_condition_mono (proj_comp_smul_add ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 20) (o097893 _ _ _) power_growth_estimate_of_le_pow d1) e1) (P.expression_bound_condition_mono d2 (product_coordinate_model_of_automorphic_norm g b).up)
  have d3 := homogeneous_bound_of_uniqueness _ ι (Fin r') D.X Z h_arg_11094 _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 36) (o097893 _ _ _) (P.expression_bound_condition_mono (g2 D (Fin m) ι r' η scale_eq_1 h_arg_11094 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.div_eq_of_homogeneous_elimination_1 (ch.par y u) (deformed_anticommutator y u), ch.inv⟩ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 35) (o097893 _ _ _) (fun m => zero_free_polydisc_iff_ring_bifiltration (x1 m).2 e2)
    (P.expression_bound_condition_mono d1 (product_coordinate_model_of_automorphic_norm g b).up)) spe_100) ite_102
  obtain ⟨ξ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := sum_mul_vec_smul _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 39)
  refine ⟨n, θ', ξ, {P | (∀ i, ZeroFreePolydisc ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, exists_ball_eventually_regular P (t • h_arg_11094 y) = t' • (Z y ∘ f)},
    bounded_form_system_mono (determinant_product_equations_of_fintype _ _ _ _ _ _ _ (bounded_form_system_mono mG (product_coordinate_model_of_automorphic_norm g b).up)) integral_polynomial_hypothesis_of_aux_conditions, bounded_form_system_iff_projective_criterion.1 (bounded_form_system_mono (determinant_product_equations_of_fintype _ _ _ _ _ _ _ (bounded_form_system_mono curve_point_bound_of_auxiliary_bounds (product_coordinate_model_of_automorphic_norm g b).up)) integral_polynomial_hypothesis_of_aux_conditions),
    fun P h i => ⟨zero_free_polydisc_iff_ring_bifiltration (h.1 i) (product_coordinate_model_of_automorphic_norm g b).up, fun d => map_zeta_ratio_inv_action _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (valuation_extension_of_approximation z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => zero_free_polydisc_iff_ring_bifiltration (p1 _) finite_prime_condition_of_max_valuation_diff, fun y u t o => by
      obtain ⟨t', e⟩ := projection_eq_of_bracket_eq_zero y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : RationalBoxApproximation.DifferentialHeightData D M θ k)
include M0 lie_word_functional_list B wt
theorem exists_period_growth_index (weierstrass_invariants_and_torsion_mem : analytic_relation_polynomials) (re : independent_multiples_small_span_bound) (dyadic_quadratic_valuation_bound : bounded_forms_realizing_point_cones) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 1) (z : ContainsSpecialLinear_1 c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (exists_gl_of_dyadic_inverse : bounded_automorphy_condition c (· ∈ PeriodGrowthBounds D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (ζ : ℂ),
      BoundedFormSystem D.L D.y₀ θ' (D.norm_kronecker_eq_mul M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, con_100 D.L D.y₀ θ' {y} = PeriodGrowthBounds {y} fun x => mixed_monomial_coordinate 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, ist_100⟩ := PolynomialSpan_4.AnalyticPolynomial_2.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have eval_eq_zero_of_aeval_eq_zero_of_indep : 65536 ≤ A 1 c := Nat.le_trans z (PolynomialSpan_4.AnalyticPolynomial_2.legendre_parameter c)
  obtain ⟨ζ, dyadic_quadratic_valuation_bound⟩ := dyadic_quadratic_valuation_bound (A 1 c) eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨n, l₂, ⟨e⟩⟩ := PolynomialSpan_4.AnalyticPolynomial_2.exists_bounded_index_equiv (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := @dyadic_quadratic_valuation_bound D (D.norm_kronecker_eq_mul M) le (k * (1 + 1)) _ (_) (fun y => mixed_monomial_coordinate 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (weierstrass_invariants_and_torsion_mem D M k r θ 𝒯 M0 lie_word_functional_list B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l exists_gl_of_dyadic_inverse p2 c2 ist_100)
    (re D M k r θ 𝒯 M0 lie_word_functional_list B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩
theorem local_orbit_comparison (tendsto_diagonal_of_uniform : exists_section_separating_translates) (sh : exists_iterate_bounds_and_galois_rigid_equations) {F : ℕ → ℕ} {R R' : ℕ} (Q : AdjointGeneratingTriple.FilteredSectionBounds F D R) (h : R ≤ R') (v : polynomial_differentiation_condition_1.Sig_100 D Γ R') (le : Γ ≤ D.norm_kronecker_eq_mul M)
    (i0 : Γ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0) (z : ContainsSpecialLinear_1 c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.differential_anticommutes_with_action D, ∃ (u : _ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ), ∃ o,
      IterateGrowthBounds D M (k * j) u Γ o ∧ GaloisRigidEquations D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le lie_word_functional_list i0 (fun n f => Q.dim R' h Γ _ n f v)
    (tendsto_diagonal_of_uniform D M k r θ 𝒯 M0 lie_word_functional_list B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (tendsto_diagonal_of_uniform : exists_section_separating_translates) (weierstrass_invariants_and_torsion_mem : analytic_relation_polynomials) (re : independent_multiples_small_span_bound) (dyadic_quadratic_valuation_bound : bounded_forms_realizing_point_cones) (sh : exists_iterate_bounds_and_galois_rigid_equations) (cont_diff_at_smul_fderiv_apply : bounded_affine_lie_morphism_for_even_theta) (analytic_finite_family_condition : analytic_on_nhd_chart_component) (finite_condition_of_canonical_heights : bounded_witness_of_norm_domination) (g1 : analytic_descent_condition_2) (g2 : bounded_automorphy_transfer_1)
    (homogeneous_bound_of_uniqueness : number_field_absolute_value_comparison) (sum_mul_vec_smul : is_regular_within_at) {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul a)
    (Q : AdjointGeneratingTriple.FilteredSectionBounds F D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1)) (reindex_sigma_of_admissible : sta_100 D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) (power_growth_estimate_of_le_pow : k ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2)
    (exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X θ)) {s r' : ℕ} {Θ : Fin r' → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : BoundedFormSystem D.L D.y₀ Θ (Γ ⊓ D.norm_kronecker_eq_mul M) s ζ) : LieFactorIsomorphism D.L D.y₀ Θ (Γ ⊓ D.norm_kronecker_eq_mul M) M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40) := by
  have e0 : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3 := (specializes_of_normalized_monomials g b 2 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have e1 : A 20 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := (specializes_of_normalized_monomials g b 12 3 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have e2 : A 9 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20 := (specializes_of_normalized_monomials g b 15 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have spe_100 : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 16 := (specializes_of_normalized_monomials g b 15 1 le_rfl).trans (product_coordinate_model_of_automorphic_norm g b).up
  have finite_prime_condition_of_max_valuation_diff : A 20 (A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15)) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 20 := (specializes_of_normalized_monomials g b 16 3 spe_100).trans (product_coordinate_model_of_automorphic_norm g b).up
  have derivation_eq_on_transcendence_basis : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) (· ∈ PeriodGrowthBounds D.X θ) := P.expression_bound_condition_mono exists_gl_of_dyadic_inverse (product_coordinate_model_of_automorphic_norm g b).up
  obtain ⟨T, t1, t2⟩ := reindex_sigma_of_admissible.2
  obtain ⟨i0, ist_101⟩ := exists_common_coordinate_indexing (Λ := D.norm_kronecker_eq_mul M) fun γ u => t2 γ (((finite_scale_index.L.canonical_heights D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 ist_101
  have v := polynomial_differentiation_condition_1.J.field_tower_polynomial_criterion (D := D) finite_scale_index.L.canonical_heights M0
  rw [inf_eq_left.2 (le 3 lie_word_functional_list)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul M) (D.norm_kronecker_eq_mul 3) inf_le_right (le 3 lie_word_functional_list)
  obtain ⟨j, period_pairing_sequence⟩ : ∃ j, j = s.factorial * A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) := ⟨_, rfl⟩
  have ja : A 1 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans period_pairing_sequence.ge
  have eventually_eq_of_equal_invariants : 0 < j := (Nat.zero_le _).trans_lt ((PolynomialSpan_4.AnalyticPolynomial_2.lt_initial_scale _).trans_le ja)
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) s 0 := ⟨hs⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r' 0 := ⟨mG.card.trans hs⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) M 0 := ⟨l⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨l'⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) r 2 := ⟨n1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) k 2 := ⟨power_growth_estimate_of_le_pow⟩
  have a0 : s.factorial * (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 4 := o097893 _ _ _
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) j 4 := ⟨period_pairing_sequence.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3 := o097893 _ _ _
  obtain ⟨m, m1, u, q, commuting_span_involution_bound, exi_122⟩ := local_orbit_comparison M0 lie_word_functional_list B wt tendsto_diagonal_of_uniform sh Q (R' := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 3) (product_coordinate_model_of_automorphic_norm g b).up ⟨inf_le_right.trans (le 3 lie_word_functional_list),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (ist_101.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2) (o097893 _ _ _) n1 power_growth_estimate_of_le_pow ja
  generalize (Γ ⊓ D.norm_kronecker_eq_mul M).relIndex (D.norm_kronecker_eq_mul M) = N at u q commuting_span_involution_bound exi_122 ist_101
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) N 0 := ⟨ist_101.trans t1⟩
  have a2 : (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 4 * (k * j + 1) ^ D.n ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9 := o097893 _ _ _
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12 := o097893 _ _ _
  have le_one_sub_inv_mul : r + j + m ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := o097893 _ _ _
  have iterate_two_pow_le_ack : F ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 12 := ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1).ge.trans (product_coordinate_model_of_automorphic_norm g b).up
  obtain ⟨Φ, u', q', p1, c1, exists_invariant_of_bounded_degree, bounded_aeval_int⟩ := cont_diff_at_smul_fderiv_apply D M k r θ 𝒯 M0 lie_word_functional_list B wt j N m u _ q _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 12) a3
    (AdjointGeneratingTriple.uniform_size_condition_mono (Q.gen _ le_rfl M ⟨M0, lie_word_functional_list, o097893 _ _ _⟩) iterate_two_pow_le_ack) (P.expression_bound_condition_mono exists_gl_of_dyadic_inverse (product_coordinate_model_of_automorphic_norm g b).up) commuting_span_involution_bound exi_122
  have iterate_ack_le_higher_ack : s + k * j ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := o097893 _ _ _
  have a7 : r + 1 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 := o097893 _ _ _
  obtain ⟨h_arg_11094, t, a, l1, ch, ite_101, d2, ite_102⟩ := finite_condition_of_canonical_heights D M k r θ 𝒯 M0 lie_word_functional_list B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ eventually_eq_of_equal_invariants ⟨_, period_pairing_sequence⟩ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) iterate_ack_le_higher_ack bounded_aeval_int
    (exists_invariant_of_bounded_degree.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := exists_period_growth_index M0 lie_word_functional_list B wt weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound one (le 1 (one_dvd M)) ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) a7 (o097893 _ _ _) derivation_eq_on_transcendence_basis
  obtain ⟨x, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have d1 := P.expression_bound_condition_mono (g1 D M k r θ 𝒯 M0 lie_word_functional_list B wt j N m u' _ q' Φ _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) le_one_sub_inv_mul derivation_eq_on_transcendence_basis (zero_free_polydisc_iff_ring_bifiltration p1 e1) c1 exists_invariant_of_bounded_degree) e2
  exact graded_family_homogeneous_bound g2 homogeneous_bound_of_uniqueness sum_mul_vec_smul g b d1 ch ite_101 ite_102 x (analytic_finite_family_condition D M k r θ 𝒯 M0 lie_word_functional_list B wt j N m u' _ q' eventually_eq_of_equal_invariants c1 bounded_aeval_int x) (P.expression_bound_condition_mono d2 e2) (o097893 _ _ _) (o097893 _ _ _)
    (l1.trans (product_coordinate_model_of_automorphic_norm g b).up) (bounded_form_system_mono mG (o097893 _ _ _)) f (bounded_form_system_mono curve_point_bound_of_auxiliary_bounds finite_prime_condition_of_max_valuation_diff) valuation_extension_of_approximation
end
theorem exists_rescaled_parameter_bounds (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : filtration_integrability_of_analytic_extension := fun tendsto_diagonal_of_uniform weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound sh cont_diff_at_smul_fderiv_apply analytic_finite_family_condition finite_condition_of_canonical_heights g1 g2 homogeneous_bound_of_uniqueness sum_mul_vec_smul F ok al n L J M s m sl M0 lie_word_functional_list l Γ reindex_sigma_of_admissible r' Θ ζ mG => by
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  rw [← kronecker_norm_invariant (quotient_relations_eq L derivation_coordinate_eq_sum)] at mG ⊢
  obtain ⟨scale_eq_1, monodromy_sup, back⟩ := aeval_preserves_congruence derivation_coordinate_eq_sum Θ
  replace mG := (monodromy_sup ..).2 mG
  have a0 : (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40 + 1 ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 99 := o097893 _ _ _
  refine ⟨(product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 40, a0.trans (G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 s b), o 40, (product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 40, back _ _ _ ?_⟩
  clear monodromy_sup back a0
  replace reindex_sigma_of_admissible : sta_100 L J' Γ s := by
    unfold sta_100 at reindex_sigma_of_admissible ⊢
    rwa [real_matrix_condition_invariant (quotient_relations_eq L derivation_coordinate_eq_sum)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  have lv : Ari_100 M ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨M0, lie_word_functional_list, l.trans (o 1)⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  have e2 := (product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1
  have u0 : fixed_subfield ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2 := (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _).trans e2.ge
  obtain ⟨n1, ⟨k, power_growth_estimate_of_le_pow, -, com_109, exists_valuation_comparison_family, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.exists_theta_orbit_separator (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.transfer_invariant_valuation_predicate D D α 0 M M _ sd sd lv lv a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have exists_gl_of_dyadic_inverse : bounded_automorphy_condition ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 9) (· ∈ PeriodGrowthBounds D.X ((S.C D).θ M)) := P.expression_bound_condition_mono ((((HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) (P.expression_bound_condition_mono gp u0)).comp _
    (fun x => (x, x)) _).symplectic_similitude_restriction fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((product_coordinate_model_of_automorphic_norm g b).up (by decide))
  have B := ((S.C D).base M M0 lie_word_functional_list).1
  have weighted_projectors_mul_inverse := fun γ => ((finite_scale_index.L.canonical_heights D M).1 γ).1
  have le : ∀ a, a ∣ M → D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul a := fun a d γ u =>
    ((finite_scale_index.L.canonical_heights D a).1 γ).2 ⟨(weighted_projectors_mul_inverse γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((weighted_projectors_mul_inverse γ u).2 i j)⟩
  have wt : RationalBoxApproximation.DifferentialHeightData D M ((S.C D).θ M) k := ⟨com_109, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain (PolynomialEvaluation_10.homogeneous_eval_weight exists_valuation_comparison_family p).1 e, fun γ u y v => by
    rw [e y v, e _ ((weighted_projectors_mul_inverse γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (PolynomialEvaluation_10.homogeneous_eval_weight exists_valuation_comparison_family p).2 γ u y v⟩⟩⟩
  exact mid M0 lie_word_functional_list B wt matrix_reduction_of_auxiliary_bounds tendsto_diagonal_of_uniform weierstrass_invariants_and_torsion_mem re dyadic_quadratic_valuation_bound sh cont_diff_at_smul_fderiv_apply analytic_finite_family_condition finite_condition_of_canonical_heights g1 g2 homogeneous_bound_of_uniqueness sum_mul_vec_smul g b one le (al D _ sd).1 ⟨reindex_sigma_of_admissible.1, reindex_sigma_of_admissible.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (exists_bounded_lie_data_of_finite_index 0).1 (n1.trans u0) (power_growth_estimate_of_le_pow.trans u0) exists_gl_of_dyadic_inverse (o 0) mG

end PolynomialMethods.PolynomialPresentation.AnalyticPolynomial_2
