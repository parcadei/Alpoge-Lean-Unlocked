module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open RealPolynomialCoordinates
open scoped Nat

structure WittHomogeneityHypotheses : Prop where
  pow_dvd_of_mem_sup_span : number_field_integrality_condition_3
  homogeneous_ideal_dependence : number_field_integral_extension_condition
  form : base_change_volume_forms_proportional
  number_field_extension_condition_holds_9 : scaled_log_deriv_mem_valuation_subring
  cover : exists_evaluation_coordinate_integral_ratios
  span : volume_form_eq_sum_top_forms
  level : dedekind_field_condition_94
  dedekind_condition_2 : dedekind_field_degree_bound
  field : dedekind_field_domain_condition
  model : dedekind_field_extension_condition
  discriminant : number_field_local_bound_5
  relations : theta_period_matrix_criterion

structure ModelLiftingPrinciples : Prop where
  base_change_of_pullback : equivariant_family_dedekind_prime_condition
  proper : exists_local_ring_le_valuation_subring
  localRing_1 : dedekind_ideal_condition_2
  exists_finsupp_finite_place_exponents : dedekind_number_field_condition_57
  exists_scalar_transform_of_homogeneous : arithmetic_residue_condition_1
  up : number_ring_factorization
  aeval_unramified_of_derivations_eq_zero : exists_smooth_local_coordinates
  inertia_action_of_finite_order : dedekind_domain_arithmetic_condition
  taylor : affine_function_field_condition
  commutator_has_prime_power_order : dedekind_ideal_bound
  auxiliary_identity_eq : dedekind_ideal_bound_of_arithmetic_hypotheses
  degree : dedekind_ideal_estimate
  down : equivariant_family_dedekind_ideal_bound
  auxiliary_bivariate_family : has_finite_class_group
  theta : equivariant_family_dedekind_prime_condition_1
  smooth : dedekind_domain_condition_1
  top : arithmetic_order_condition

theorem uniform_threshold_bounds.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : uniform_threshold_bounds M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : uniform_threshold_bounds M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem eventual_model_height_bound_spec.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : eventual_model_height_bound_spec C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    eventual_model_height_bound_spec C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem arithmetic_growth_of_auxiliary_bounds (K : WittHomogeneityHypotheses) (S : ModelLiftingPrinciples) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : GradedOperatorExpansion.uniform_matrix_bound M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : dedekind_estimate_1 L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → uniform_model_condition g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, combined_degree_bound_4 M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    ComplexPeriodPresentation ∧ eventual_model_height_bound_spec C ∧ uniform_triple_bound C :=
  have exists_scalar_transform_of_homogeneous := S.exists_scalar_transform_of_homogeneous S.base_change_of_pullback S.proper S.localRing_1 S.exists_finsupp_finite_place_exponents
  have smooth := S.smooth S.down (S.auxiliary_bivariate_family K.cover K.span K.level K.field K.model S.down) K.dedekind_condition_2 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.auxiliary_identity_eq K.pow_dvd_of_mem_sup_span K.homogeneous_ideal_dependence K.form S.aeval_unramified_of_derivations_eq_zero S.up
      (S.inertia_action_of_finite_order K.pow_dvd_of_mem_sup_span S.aeval_unramified_of_derivations_eq_zero) (S.commutator_has_prime_power_order K.number_field_extension_condition_holds_9 (S.taylor S.aeval_unramified_of_derivations_eq_zero))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨exists_scalar_transform_of_homogeneous, smooth.mono le, S.top exists_scalar_transform_of_homogeneous _ (smooth.mono le)⟩

end w_arith.AbelianHeights_1.Neron_1
