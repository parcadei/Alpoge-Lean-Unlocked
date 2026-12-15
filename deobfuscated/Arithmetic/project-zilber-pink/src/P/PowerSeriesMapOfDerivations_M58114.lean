import P.PolynomialFiltrationCondition_M76546
import P.MatrixReductionOfAuxiliaryBounds_M66877
import P.PrimeQuotientEstimate_M01167

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.PolynomialIndex
open finite_scale_index U.Pol_101 B.FiniteRelationWitnesses Pointwise

theorem eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2 := fun n L J _ J' m M R r θ ζ a => by
  have h := quotient_relations_eq L m
  have h2 := mollify_congr L m
  obtain ⟨θ', p, q⟩ : ∃ θ', level_set_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (norm_kronecker_eq_mul L J') θ' M R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ := by
    rw [h, h2, kronecker_norm_invariant h]
    exact ⟨θ, (projective_image_criterion_1 L).1 a, rfl⟩
  replace q : con_100 L J' θ' = con_100 L J θ := q
  refine ⟨θ', (projective_image_criterion_1 L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨scale_eq_1, p', q'⟩ : ∃ scale_eq_1 : Fin r' → (Fin n → Fin (mollify_support_and_fderiv L J') → ℂ) → ℂ,
        (∀ i, automorphic_function_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (Γ ⊓ norm_kronecker_eq_mul L J' M) w (scale_eq_1 i)) ∧
          evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') scale_eq_1 = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) Θ := by
      rw [h, h2, kronecker_norm_invariant h]
      exact ⟨Θ, fun i => (prime_quotient_estimate L).1 (o i), rfl⟩
    replace q' : con_100 L J' scale_eq_1 = con_100 L J Θ := q'
    have := b Γ (by unfold sta_100; rwa [real_matrix_condition_invariant h]) V (by rwa [closed_invariant h h2]) r' scale_eq_1 δ D e K e0 f z
      ⟨⟨w, l, fun i => (prime_quotient_estimate L).2 (p' i)⟩, by rwa [q', h, kronecker_norm_invariant h], by rwa [q, q', h]⟩ (by unfold height_region_condition; rwa [q', h])
    unfold subgroup_growth_condition height_region_condition at this ⊢
    rwa [q, h, domain_pair_invariant h h2, valuation_extension_invariant h h2, dyadic_derivation_invariant h, subgroup_growth_eq h] at this
  · unfold level_degree_bound has_bounded_height_1 is_arithmetic_subgroup at e ⊢
    rwa [q, h, kronecker_norm_invariant h, real_matrix_condition_invariant h, domain_pair_invariant h h2, valuation_extension_invariant h h2, dyadic_derivation_invariant h, subgroup_growth_eq h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : NoetherianSetSystem Γ T j C C' S S' K K') (q : NoetherianSetSystem Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.FiniteRelationWitnesses.RootCorootAxioms C' Y) (z : S' Z) (h : Y ⊆ permuted_coordinate_valuation_gap Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ exi_103 C' Z' = exi_103 C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.power_series_map_of_derivations y
  obtain ⟨t, m, e⟩ := q.complexity_select_option y' (q.uniform_bound_self_adjoint_integral_matrix s).1 ((subset_valuation_closure.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.uniform_bound_self_adjoint_integral_matrix s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, valuation_set_mono e, by
    rw [p.indicator_difference (q.uniform_bound_self_adjoint_integral_matrix s').1, p.indicator_difference (q.uniform_bound_self_adjoint_integral_matrix s).1, ← q.indicator_difference (q.uniform_bound_self_adjoint_integral_matrix s').1, ← q.indicator_difference (q.uniform_bound_self_adjoint_integral_matrix s).1, smul_mem_valuation_gap (q.t t m)]⟩

theorem power_series_map_of_derivations (lv : finite_scale_index.F.CanonicalHeights_1) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) (galois_valuation_estimate : B.cut_out_in_weight_translate_and_iterate) (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) : general_type_finite_sup_condition := fun D M Γ _ ar S V W o l => by
  let := map_tensor_action_1 D.n
  obtain ⟨n, -⟩ := exists_bezout_on_zero_locus D Γ ar
  obtain ⟨-, -, -, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.norm_kronecker_eq_mul 1 := fun γ g => RationalBoxApproximation.mem_unit_bound_of_transformation lv (ar.1 γ g)
  have matrix_submodule_bound_combined : ∀ γ, real_matrix_condition D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, ad_cube_apply_eq_ad_apply, -, core_condition_22⟩ := exists_quartic_duplication_matrix (H := D.norm_kronecker_eq_mul 1) (fun γ g => matrix_submodule_bound_combined γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)) fun γ g => matrix_submodule_bound_combined γ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g)
  have i : sta_100 D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => core_condition_22 γ (RationalBoxApproximation.mem_unit_bound_of_transformation lv g)⟩
  obtain ⟨P, -, p⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i ⟨ar.1, _, le_rfl, matrix_submodule_bound_combined⟩ m1 ad_cube_apply_eq_ad_apply
  obtain ⟨Q, -, q⟩ := definable_chart_fiber_condition lv exists_valuation_comparison_family exists_bezout_on_zero_locus galois_valuation_estimate i (Γ := D.norm_kronecker_eq_mul 1) ⟨fun γ g => RationalBoxApproximation.algebraic_adjoin_of_dimension_gap lv g, U, le_rfl, fun γ g =>
    (core_condition_22 γ (RationalBoxApproximation.mem_unit_bound_of_transformation lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) ad_cube_apply_eq_ad_apply
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans subset_valuation_closure)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, RationalBoxApproximation.mem_unit_bound_of_transformation lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : matrix_domain_condition D.L D.y₀ Γ = SiegelGeometry.F.matrix_domain_condition D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by
    unfold matrix_domain_condition; rw [show Closed_1 D.L D.y₀ Γ = _ from funext fun W => propext (exists_valuation_comparison_family D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = SiegelGeometry.F.dim D.X (RationalBoxApproximation.finite_closure_of_mul_sub_mul D Γ) := by unfold dim exists_convex_interpolation_data; rw [e]; rfl
  have p := (polynomial_bound_by_sixth_power W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, dyadic_derivation_condition D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, congrArg sSup unit_equation_ratio_height_le⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, dyadic_derivation_condition D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := power_growth_estimate_of_le_pow _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold local_derivation_defect at *
  omega
end PolynomialMethods.ArithmeticPolynomials_9.PolynomialIndex
