import P.ExistsMapOfProjectiveRelations_M75138
import P.PeriodLatticeTransform_M23627
import P.ExistsGeometricBoundOfGenerators_M57893
import P.TransferDefinableIffFromDistinguishedM_M93129

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex Set Filter Topology Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data coordinate_specialization_condition dim_saturation_eq)
open Metric MvPolynomial
variable {D : IsHypersurfacePresentation} {Λ Γ : Subgroup (matrix_transformation_group D.n)}

def SelfAdjointLieProjection (D : IsHypersurfacePresentation) (G : Subgroup (matrix_transformation_group D.n)) (U : RootCorootAxioms D.n) (S : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∃ y, D.lie_subspace_compatible U y ∧ S = mem_of_iterate_smul_relation G (D.analytic_sequence_of_auxiliary_hypotheses U y)
theorem analytic_sequence_map (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 1) {U y} (h : D.lie_subspace_compatible U y) :
    D.lie_subspace_compatible (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) ∧ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) := by
  obtain ⟨a, b, -⟩ := lie_compatible_arithmetic_action D D _ U y ((lv D 1).2 γ (algebraic_adjoin_of_dimension_gap lv g)) h
  rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem chart_fiber_eq {U y x} (h : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) : D.analytic_sequence_of_auxiliary_hypotheses U x = D.analytic_sequence_of_auxiliary_hypotheses U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (derivation_residue_set U).add_mem_iff_left h.2]
theorem lie_projection_iff_subgroup_orbit (le : Λ ≤ Γ) (U S') : SelfAdjointLieProjection D Γ U S' ↔ ∃ S, SelfAdjointLieProjection D Λ U S ∧ S' = SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ S := by
  simp only [subgroup_image_eq_orbit]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (relation_closure_subset le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (relation_closure_subset le _)⟩⟩

theorem exists_self_adjoint_lie_projection (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (K : NormalLevelSubgroup D θ Γ Λ) :
    SiegelGeometry.F.zilber_pink_height_bound_2 D.X (finite_closure_of_mul_sub_mul D Λ) fun S => ∃ U, SelfAdjointLieProjection D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, SelfAdjointLieProjection D Λ U S) → SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, SelfAdjointLieProjection D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨exists_valuation_adapted_coordinates D, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩, rfl⟩,
      fun x v => subset_group_saturation _ _ ⟨(saturation_of_divisor_data.1 w.1).1 v, L.mem_derivation_residue_set_top⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y').Nonempty},
      ∃ V, SelfAdjointLieProjection D Λ V (mem_of_iterate_smul_relation Λ (D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := analytic_sequence_map lv lie_compatible_arithmetic_action (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.lie_subspace_compatible_inf ((polynomial_continuity_2 D U y u).1 x a).1 ((polynomial_continuity_2 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← chart_fiber_eq a, ← chart_fiber_eq b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.derivation_residue_inf.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.derivation_residue_inf.le v.2).1⟩, v.1, (L.derivation_residue_inf.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => mem_of_iterate_smul_relation Λ (D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 (α⁻¹ * β) '' D.analytic_sequence_of_auxiliary_hypotheses U' y' := ⟨hp, q, hq, by rw [matrix_mul_action_eq_comp_apply, ← e, inverse_action_action]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (matrix_mul_action_eq_comp_apply _ _ x).symm⟩
theorem orbit_mem_and_coordinates (fr : weighted_irreducibility_automorphism_condition) {y : ℂ → complex_coordinate_condition D.n ℝ} {F : ℂ → DifferentialGeneratingSystem D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IntegralDifferentialBasis D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, ana_103, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((ana_103 _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem power_series_model_estimate (hc : Lie.bounded_convex_lie_chart_laws) (aeval_eq_zero_iff_of_prime_relation : G.analytic_polynomial_hypothesis) {y : ℂ → complex_coordinate_condition D.n ℝ} {F : ℂ → DifferentialGeneratingSystem D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IntegralDifferentialBasis D.L D.y₀ (y t) (F t)) (map_ring_bifiltration_exp_mul_exp : D.PowerSeriesIntegralModel y) {a : ℕ}
    (tr : complex_curve_height_bound a fun t (p : Fin D.n × Fin (mollify_support_and_fderiv D.L D.y₀)) => F t p.1 p.2) : SiegelGeometry.complex_family_growth a fun t => D.co D.y₀ (y t) := by
  refine aeval_eq_zero_iff_of_prime_relation D y (fun t => of fun p q => if h : q.1 < mollify_support_and_fderiv D.L D.y₀ then F t p ⟨q, h⟩ else 0) a map_ring_bifiltration_exp_mul_exp (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [SiegelGeometry.exists_uniform_residue_bound, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.exi_101 (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, residue_entry_eq_scaled_transpose, ← ad_of_real, Sym_100.ContinuousMatrices_1.frame_matrix_mul (D := Sym_100.ContinuousMatrices_1.com_124 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : mollify_support_and_fderiv D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : transform_compatible D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (projection_eq_gram_formula (adjoint_intertwining_criterion hc (f2 t u).1) (field_range_le_of_ratios_generate (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < mollify_support_and_fderiv D.L D.y₀
    · simpa only [SiegelGeometry.exists_uniform_residue_bound, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem analytic_estimate_of_symplectic_shift (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (hc : Lie.bounded_convex_lie_chart_laws) (fr : weighted_irreducibility_automorphism_condition) (ch : differential_continuity_condition_36) (as : holds_for_admissible_forms)
    (aeval_eq_zero_iff_of_prime_relation : G.analytic_polynomial_hypothesis) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : NormalLevelSubgroup D θ Γ Λ)
    (bracket_quadratic_form_le : SiegelGeometry.F.NoetherianHeightHypotheses D.X (finite_closure_of_mul_sub_mul D Γ)) (definable_exists_finite_coefficient_data : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y)))
    (d3 : ∀ Z, SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) Z →
      SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) (mem_of_iterate_smul_relation Γ Z) = SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) Z))
    (analytic_complexity_bound : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y)) = D.dyadic_quadratic_valuation_bound U y)
    (y : ℂ → complex_coordinate_condition D.n ℝ) (F : ℂ → DifferentialGeneratingSystem D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IntegralDifferentialBasis D.L D.y₀ (y t) (F t)) (map_ring_bifiltration_exp_mul_exp : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, SelfAdjointLieProjection D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Γ) V → y '' ball 0 1 ⊆ V →
      complex_curve_height_bound a (fun t (p : Fin D.n × Fin (mollify_support_and_fderiv D.L D.y₀)) => F t p.1 p.2) →
        SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) S < a + SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := orbit_mem_and_coordinates fr f1 f2
  have a0 := fun a => power_series_model_estimate hc aeval_eq_zero_iff_of_prime_relation f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, map_ring_bifiltration_exp_mul_exp⟩ (a := a)
  obtain ⟨t₀, h₀, map_ring_bifiltration_exp_mul_exp⟩ := map_ring_bifiltration_exp_mul_exp
  obtain ⟨-, -, -, -, ψ, -, curve_point_vanishing_of_fiber_hypotheses⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.DifferentiablePointGerm f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, family_projection_1, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.integral_of_derivation_valuation_bounds c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg family_projection_1.le]
    exact mul_lt_of_lt_one_right family_projection_1 (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.DifferentiablePointGerm f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 family_projection_1) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 family_projection_1.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg family_projection_1.le, div_lt_one family_projection_1]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => map_ring_bifiltration_exp_mul_exp ((curve_point_vanishing_of_fiber_hypotheses _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (curve_point_vanishing_of_fiber_hypotheses _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, evr_100, blm_100⟩ := (saturation_of_divisor_data.1 (definable_exists_finite_coefficient_data U _ u1)).2 _ (f2 t u).1 z
    exact evr_100 (ext f p (fun s w => blm_100 _ (subset_group_saturation _ _ (mem_subfield_of_algebraic_sequence s w))) t u)
  refine (analytic_complexity_bound U _ u1).trans_lt (triple_sub_one_mul_eq_zero a (SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ SiegelGeometry.F.exists_valuation_comparison_family θ, D.DifferentiablePointGerm f := fun f ⟨_, P, _, _, e⟩ => e ▸ (mv_polynomial_eval_mem B.integral_of_derivation_valuation_bounds P).1
  have z := (mul_106 _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have map_zeta_ratio_inv_action : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ SiegelGeometry.F.exists_valuation_comparison_family θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := differential_continuity_condition.ControlledDifferentialFactorization.closed_refinement_of_subset c.cl n1 n c.act c.definable_of_prime_presentations z v1 fun x u => by_contra fun w =>
    let ⟨f, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 (c.exists_nsmul_mem_lattice_span v1)).2 x u.1 w
    blm_100 (u.2 f evr_100 fun p t => def_100 p ((subgroup_image_eq_orbit _ V).ge (subset_group_saturation _ _ (l t))))
  rw [← four_tuple_coordinates, subgroup_image_eq_orbit] at z map_zeta_ratio_inv_action
  exact (rel shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators B.model z ⟨_, map_zeta_ratio_inv_action 0 o, hc₀⟩ ((d3 Z determinant_product_equations_of_fintype).ge.trans ((n1 _ _ _ bracket_quadratic_form_le).2.2.2.1 _ _
    ((subgroup_image_eq_orbit Γ Z).ge.trans ((differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono unit_equation_ratio_height_le).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (map_zeta_ratio_inv_action _ (m t s).2) (m t s).1⟩

theorem differential_elimination_bound (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) (shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field) (mul_106 : SiegelGeometry.F.projective_image_homogenization_principle) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (hc : Lie.bounded_convex_lie_chart_laws)
    (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (fr : weighted_irreducibility_automorphism_condition) (ch : differential_continuity_condition_36) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (exists_valuation_comparison_family : dehomogenization_coeff_spec_1) (sp : valuative_field_condition_2)
    (snd : absolute_value_hypothesis → lattice_pair_integral_polynomial_condition_1) : G.analytic_differentiability_condition_38 := fun bounded_aeval_int as al symplectic_comparison_of_auxiliary_bounds aeval_eq_zero_iff_of_prime_relation _ ge => by
  suffices h : ∀ (D : IsHypersurfacePresentation) Γ, is_arithmetic_subgroup D.L D.y₀ Γ → half_finrank_and_least_superset_condition D.L D.y₀ Γ ∧ exceptional_height_condition_2 D.L D.y₀ Γ ∧ finite_submodule_family_for_least_supersets D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd bounded_aeval_int n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := bounded_aeval_int D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := exists_map_of_projective_relations n1 exists_bounded_integer_kernel_generators p2 lv symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp B ar
  have mul_vec_eq_zero_of_det_ne_zero := exists_self_adjoint_lie_projection lv polynomial_continuity_2 lie_compatible_arithmetic_action K
  have affine_relation_system_and := analytic_estimate_of_symplectic_shift n1 shifted_commutator_sandwich_eq_zero mul_106 exists_bounded_integer_kernel_generators hc fr ch as aeval_eq_zero_iff_of_prime_relation B K
  obtain ⟨g1, exi_119, le, iterate_bound_of_small_index, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.norm_kronecker_eq_mul 1 → ∀ U (γ : G), ∃ U', ∀ S, SelfAdjointLieProjection D Λ U S → SelfAdjointLieProjection D Λ U' (arithmeticAction_1 γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (analytic_sequence_map lv lie_compatible_arithmetic_action (a γ.2) u).1, by rw [e, closure_arithmetic_image nm (a γ.2), (analytic_sequence_map lv lie_compatible_arithmetic_action (a γ.2) u).2]⟩⟩
  obtain ⟨bracket_quadratic_form_le, -, -, definable_exists_finite_coefficient_data, -⟩ := le_pow_of_exponent_le _ _ (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ D.X (finite_closure_of_mul_sub_mul D Λ) (finite_closure_of_mul_sub_mul D Γ) (fun S => ∃ U, SelfAdjointLieProjection D Λ U S)
    (fun S => ∃ U, SelfAdjointLieProjection D Γ U S) n c'.act c'.definable_of_prime_presentations c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((lie_projection_iff_subgroup_orbit le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (lie_projection_iff_subgroup_orbit le U S').2 ⟨S, h, e⟩⟩⟩) mul_vec_eq_zero_of_det_ne_zero
  have d3 : ∀ Z, SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) Z →
      SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) (mem_of_iterate_smul_relation Γ Z) = SiegelGeometry.F.dim D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) Z) := fun Z z => by
    rw [← subgroup_image_eq_orbit, ← subgroup_image_eq_orbit, dim_saturation_eq c.cl n1 n c.act c.definable_of_prime_presentations z, dim_saturation_eq c'.cl n1 n c'.act c'.definable_of_prime_presentations z]
  have analytic_complexity_bound : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y)) = D.dyadic_quadratic_valuation_bound U y := fun U y u => by
    rw [← relation_closure_subset le, d3 _ (sp U y u), relation_closure_subset iterate_bound_of_small_index, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have affine_lie_morphism_of_torsion_fixed : conjugate_projector_intertwining D.L D.y₀ Γ = fun U y => mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.specialization_of_transported_domain n1 n (t1 g1) (lie_projection_iff_subgroup_orbit le) mul_vec_eq_zero_of_det_ne_zero (c.specialization_of_matrix_domain n1 n (t1 exi_119) (lie_projection_iff_subgroup_orbit iterate_bound_of_small_index) mul_vec_eq_zero_of_det_ne_zero fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold half_finrank_and_least_superset_condition exceptional_height_condition_2 finite_submodule_family_for_least_supersets height_comparison_2 real_locus_dimension real_coordinate_set_condition dim exists_convex_interpolation_data matrix_domain_condition
  rw [e, affine_lie_morphism_of_torsion_fixed]
  exact ⟨⟨fun U y u => ⟨definable_exists_finite_coefficient_data.1 _ ⟨U, y, u, rfl⟩, analytic_complexity_bound U y u⟩, definable_exists_finite_coefficient_data.2⟩, affine_relation_system_and bracket_quadratic_form_le (fun U y u => (definable_exists_finite_coefficient_data.1 _ ⟨U, y, u, rfl⟩).1) d3 analytic_complexity_bound, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end finite_scale_index.RationalBoxApproximation
