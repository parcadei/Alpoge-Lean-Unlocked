import P.ExistsMonicDivisionDegreeBound_M87988
import P.FieldRangeLeOfRatiosGenerate_M89540

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
open finite_scale_index MvPolynomial PolynomialMethods.K Metric Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialEvaluation_6 (homogeneous_family_smul_pow period_growth_bounds_map)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem image_mem_period_growth_bounds {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ PeriodGrowthBounds X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem period_growth_chart_eq {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) (p : complex_coordinate_condition D.n ℝ → μ → ℂ) : PeriodGrowthBounds D.X p = PeriodGrowthBounds c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × MonomialPhaseOperator κ k → ℂ}
theorem abs_val_form_le (ana_103 : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : MonomialPhaseOperator κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [exists_ball_eventually_regular, exists_denominator_dual_derivation_basis, eval_bounded_polynomial_1]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (ana_103.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem exists_quartic_duplication_matrix (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) (weierstrass_invariants_and_torsion_mem : polynomial_descent_of_iterate) (o : IsOpen Ω) (norm_sq_mul_pow_le_sum_of_squares : Bornology.IsBounded Ω) (ana_103 : DifferentiableOn ℂ θ Ω) (scaled_product_le : subfield_analytic_condition Ω θ) (com_109 : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, Num_100 (PeriodGrowthBounds Ω θ) Y' k (exists_denominator_dual_derivation_basis (γ t)))
    (L : weighted_adjoint_sum_eq_basis_sum Ω fun v => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ 0)) (θ v)) {x} (m : x ∈ PeriodGrowthBounds Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ t)) x) (e • exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have symmetric_shear_conjugation := g 0 (mem_ball_self one_pos)
  have E := (period_growth_bounds_map symmetric_shear_conjugation.hom com_109 Ω θ).symm.trans symmetric_shear_conjugation.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, image_mem_period_growth_bounds θ m, rfl⟩
  have transfer_definable_iff_from_distinguished_model := abs_val_form_le ana_103 d
  have h_loc_7594 : subfield_analytic_condition Ω fun v => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := scaled_product_le v m v' m' (symmetric_shear_conjugation.inj _ (image_mem_period_growth_bounds θ m) _ (image_mem_period_growth_bounds θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(map_ring_bifiltration_exp_mul_exp w o).1, PolynomialEvaluation_6.homogeneous_elimination_of_map symmetric_shear_conjugation.hom (map_ring_bifiltration_exp_mul_exp w o).2⟩⟩
  have nz : ∀ v ∈ Ω, exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := weierstrass_invariants_and_torsion_mem N μ Ω _ o norm_sq_mul_pow_le_sum_of_squares transfer_definable_iff_from_distinguished_model (admissible_polynomial_family_estimate N μ Ω _ o L h_loc_7594) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => exists_ball_eventually_regular (exists_denominator_dual_derivation_basis (γ t)) (θ v)) 0 :=
    (transfer_definable_iff_from_distinguished_model.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [homogeneous_family_smul_pow symmetric_shear_conjugation.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => homogeneous_family_smul_pow (g t u).hom s _)
end

theorem analytic_bound_of_arithmetic_data (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (analytic_at_of_local_condition : theta_chart_analyticity_condition) (l1 : analytic_intermediate_field_condition_3) (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) (weierstrass_invariants_and_torsion_mem : polynomial_descent_of_iterate) (analytic_at_orbit_coordinates : number_field_relation_condition_1) (torsion_vanishing_of_degree_bound : analytic_differential_criterion) : number_field_absolute_value_condition_17 := by
  intro D M κ _ θ 𝒯 M0 lie_word_functional_list B μ _ k a₀ com_109 h exists_uniform_adjoint_residual_bound R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨ana_103, li, scaled_product_le⟩ := analytic_at_of_local_condition D M κ θ 𝒯 M0 lie_word_functional_list B c
  have translation_operator : PositiveTraceInvolution c.Ω (fun v => θ (c.pt v)) fun v => exists_ball_eventually_regular a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_uniform_adjoint_residual_bound _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => projection_eq_of_bracket_eq_zero _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 ana_103 li com_109 h translation_operator
  rw [period_growth_chart_eq c θ] at y
  rw [period_growth_chart_eq c fun y => exists_ball_eventually_regular a₀ (θ y)] at y'
  have z : 0 ∉ PeriodGrowthBounds c.Ω fun v => exists_ball_eventually_regular a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (translation_operator v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small analytic_at_orbit_coordinates torsion_vanishing_of_degree_bound b n n' l y y' z g₀ fun γ d g x m =>
    exists_quartic_duplication_matrix admissible_polynomial_family_estimate weierstrass_invariants_and_torsion_mem c.op.1 c.op.2.2.1 ana_103.differentiableOn scaled_product_le com_109 z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((period_growth_chart_eq c θ).le (image_mem_period_growth_bounds θ m))⟩

end PolynomialMethods.IntegralExtensionTheory.DualDerivationBasis
