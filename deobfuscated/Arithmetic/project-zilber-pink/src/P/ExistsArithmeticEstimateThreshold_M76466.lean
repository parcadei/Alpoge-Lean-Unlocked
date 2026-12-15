import P.FiniteBoundedProjectivePoints_M73758
import P.PolynomialDegreeCondition_M20384

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison
open differential_continuity_condition.ControlledDifferentialFactorization (closed_subset_cone)
variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} (v : RationalMatrixAlgebraConditions) (ar : is_arithmetic_subgroup D.L D.y₀ Γ)
include v ar

theorem polynomial_estimate_of_theta_field (galois_valuation_estimate : matrix_descent_1) (bounded_polynomial_projection : form_zero_locus_characterization) (ms : finite_index_condition) {S : DerivationEmbeddingInvariance} (complex_of_rooted_direction_system : theta_relations_field_condition S) : absolute_value_field_hypothesis D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := field_tower_polynomial_criterion v ar
  obtain ⟨u, p, q⟩ := coordinate_extensionality v bounded_polynomial_projection a.g1 c
  obtain ⟨t, r⟩ := exists_polynomial_growth_filtration v bounded_polynomial_projection a.g1 c i
  obtain ⟨E, e, h⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D D
  obtain ⟨Δ, g, b⟩ := exists_compatible_arithmetic_subgroup h v ar ar
  obtain ⟨m, ga⟩ := exists_independent_descent v galois_valuation_estimate b (valuation_tuple_equivalent_of_bounds v h g p) ms complex_of_rooted_direction_system (s ∪ t)
  replace b := field_tower_polynomial_criterion v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.PolynomialGrowthFiltration s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → RationalAndLocalMatrixData (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (level_monodromy_comparison (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : dyadic_derivation_condition E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (closed_fiber_of_closed h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((finite_bounded_projective_points E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => mem_of_iterate_smul_relation Δ (exists_uniform_specialization_bounds E.L E.y₀ U)).inter_of_left
    {T | dyadic_derivation_condition E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (mem_product_domain_iff h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (product_coordinate_apply u u)).symm ▸ local_matrix_data_mul_1 (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.small_range_sequence_of_det (matrix_action_mem_of_maps_le v.lv (b.g1 o) z)
  have l := b.exists_local_analytic_factorization v z
  have l' := b.exists_local_analytic_factorization v z'.1
  have f := (l'.2 ⟨l.1.1, b.exi_104 ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (inverse_action_action γ _)).mp (b.exi_104 ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := addition_formula_derivatives h v g a b l.1.1 mixed_anticommutator_eq_scaled_delta.1.1 mixed_anticommutator_eq_scaled_delta.1.2 y2
  have shifted_commutator_sandwich_eq_zero : E.sd (bound_succ_of_transfer e x y) = _ := (b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range (L.small_range_sequence_of_det z))).2.symm.trans
    ((congrArg _ g2).trans ((b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range g1)).2.trans (paired_quadratic_form_add h g1)))
  have mul_106 := special_dimension_pair_le h i w.1 j
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : D.sd x ≤ _ := sandwiched_adjoint_mem (transform_subobject_le_lie (small_range_sequence_restrict h g1))
  have scaled_product_le_scaled_sq := (bounded_arithmetic_theta_mono v.n1 a.n lift_compatibility_of_intertwining).trans (a.affine_lie_morphism_of_torsion_fixed _ _ (auxiliary_kernel_bound h g1).1).2.le
  obtain ⟨β, evr_100, _, rfl, blm_100⟩ := (derivation_eighth_power_sum v.n1 a.n (a.field_range_le_of_ratios_generate w.1).1 mixed_anticommutator_eq_scaled_delta.1.1 (a.iterate_subset_of_closed mixed_anticommutator_eq_scaled_delta.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) mixed_anticommutator_eq_scaled_delta.1.1.2.1)
  exact ⟨β, evr_100, Y, mem_biUnion ⟨⟨_, k, (congrArg (mem_of_iterate_smul_relation Δ) (small_range_sequence_spec z').2).trans f⟩, l.1.1⟩ mixed_anticommutator_eq_scaled_delta, blm_100⟩
theorem exists_arithmetic_estimate_threshold (h : Uniform_1 D.L D.y₀ Γ) : finite_coordinate_condition_5 D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := field_tower_polynomial_criterion v ar
  replace c := (c V u).1
  unfold domain_pair_condition local_derivation_defect at c
  unfold dim exists_convex_interpolation_data matrix_domain_condition at c ⊢
  rw [a.e] at c ⊢
  change {W | SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) T + 2 ≤ SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := derivation_defect_eq_dim_sub (X := D.X) (𝓕 := finite_closure_of_mul_sub_mul D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨derivation_eighth_power_sum v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [defect_eq_dim_sub_of_is_least v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.field_range_le_of_ratios_generate (closed_subset_cone w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ mem_of_iterate_smul_relation Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.iterate_subset_of_closed w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := derivation_defect_eq_dim_sub (X := D.X) (𝓕 := finite_closure_of_mul_sub_mul D Γ) t (a.iterate_subset_of_closed ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [derivation_eighth_power_sum v.n1 a.n i w k' (by omega), defect_eq_dim_sub_of_is_least v.n1 a.n s]
    omega

end finite_scale_index.WeightedAutomorphyFactor
