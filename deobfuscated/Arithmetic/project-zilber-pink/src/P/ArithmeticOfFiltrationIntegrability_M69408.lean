import P.ArithmeticCompatibility_M13139
import P.ExistsNsmulMemLatticeSpan_M14452

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family Alg_100)
open is_admissible_matrix (polynomial_sum_bound theta_coordinate_value_pow_four_transform co bounded_doubled_coordinates)
open is_admissible_matrix.C (polarization_symm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}
theorem _root_.AlgebraicPolynomials.arithmetic_of_filtration_integrability {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) (period_lattice_transform : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) (uniform_bounds_of_certificates : closure_of_points_with_constrained_ratios) (exists_ring_maps_with_nilpotent_images : filtration_integrability_condition_1) : AlgebraicPolynomials.theta_uniformity (infinite_place_bounds_1 + 1) := by
  refine fun g => differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g).up (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good (g + g)).exists_auxiliary_constant (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.multiadditive_extension (g + g)).exists_auxiliary_constant
    (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (al (g + g)).exists_auxiliary_constant (period_lattice_transform (g + g)).exists_auxiliary_constant)))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_arg_878, hg₂⟩, mu, al, period_lattice_transform⟩ ad_cube_apply_eq_ad_apply r 𝔲 h_arg_533 𝒟 h_arg_11444 B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 h_arg_14064 K p₂ b b' le cm valuation_le_of_map_le h_mem_1809
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ mem_of_iterate_smul_relation M {p.1}, ∃ z' ∈ mem_of_iterate_smul_relation M {p.2}, LieFactorIsomorphism B B' e₂ 𝔥 G z z'} = W
  have mem_sup_multiples_iff : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ mem_of_iterate_smul_relation M {p.1}, ∃ z' ∈ mem_of_iterate_smul_relation M {p.2}, LieFactorIsomorphism B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have sigma_mem_subring : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((mem_sup_multiples_iff p).1 h).1
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒮 hg
  have h_loc_9047 := a.b.adm_100 _ (r + r) M c₂ h_arg_878 hg₂
  obtain ⟨π₁, π₂, hπ, exists_injective_matrix_extension⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, valuation_bound_polynomial_eval⟩ : ∃ (B₂ : PeriodDomainRepresentation (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), analytic_polynomial_principle e :=
    let ⟨D, e, valuation_bound_polynomial_eval⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.span_products_eq_prod_span (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, valuation_bound_polynomial_eval⟩
  obtain ⟨-, _, exists_ring_maps_with_nilpotent_images⟩ := exists_ring_maps_with_nilpotent_images g r B B' B₂ e E₂ e₂ valuation_bound_polynomial_eval p₂
  obtain ⟨U, -, exists_ring_maps_with_nilpotent_images⟩ := exists_ring_maps_with_nilpotent_images G
  replace exists_ring_maps_with_nilpotent_images := exists_ring_maps_with_nilpotent_images 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (polynomial_sum_bound p.1.1 p.2.1, thi_100 e p.1.2 p.2.2)
  have power_series_ideal : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.analytic_continuity_1 g r g r).1 _ _).1 (valuation_bound_polynomial_eval.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, SmallRangeSequence (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ LieFactorIsomorphism B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := h_mem_1809 Z h.1
    obtain ⟨w, w', rfl⟩ := exists_split_fin_vector e w
    have t := (exists_ring_maps_with_nilpotent_images (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (mem_sup_multiples_iff _).2 ⟨(power_series_ideal ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.prod_map_permuted_ratio.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (is_admissible_matrix.one_matrix_action _).symm (local_approximation_bound.one_matrix_action _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (is_admissible_matrix.one_matrix_action _).symm (local_approximation_bound.one_matrix_action _).symm⟩, t⟩, rfl, t⟩
  have relation_idempotent_presentation : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => exists_injective_matrix_extension k (none, u) (.inr rfl)
  have s2 := fun u k => (exists_injective_matrix_extension (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks h.1.1
  have power_growth_estimate_of_le_pow := fun p (h : p ∈ B.X r ×ˢ B'.X r) => is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks h.2.1
  have polynomial_bound_by_sixth_power := fun p (h : p ∈ B.X r ×ˢ B'.X r) => coordinate_product_ne_zero (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : Closed_1 (B.X r ×ˢ B'.X r) (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (exists_generators_with_coordinate_ratios 𝒟.θ θ p.1) (exists_generators_with_coordinate_ratios h_arg_11444.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact saturation_of_divisor_data.2 ⟨sigma_mem_subring, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, h_loc_9621, -, t₀⟩ := (mem_sup_multiples_iff _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((exists_ring_maps_with_nilpotent_images _ _).2 t₀)
    obtain ⟨h_arg_43⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, h_arg_1630, b₂⟩ := x.base B₂.D M m0 ad_cube_apply_eq_ad_apply
    have c0 := ((((period_lattice_transform _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂ _ Θ h_arg_1630 b₂).2.1 ⊤).1 _).1 (al _ _ h_arg_43 ad_cube_apply_eq_ad_apply B₂ _ Θ h_arg_1630 b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : Closed_1 (B.X r ×ˢ B'.X r) (exists_valuation_comparison_family fun p => sum_vanishes_iff_on_uniqueness_sets (Θ (bound_succ_of_transfer e p.1.2 p.2.2)) (sum_vanishes_iff_on_uniqueness_sets (co M p.1.1) (co M p.2.1))) W :=
      exists_polynomial_lift_with_support c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) sigma_mem_subring fun p h => ⟨(power_series_ideal p).2 h, fun i => by
        rw [PeriodDomainRepresentation.exists_generators_with_coordinate_ratios, relation_idempotent_presentation p h, mul_comm]; rfl, (mem_sup_multiples_iff p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := product_theta_of_lie_height x valuation_bound_polynomial_eval ad_cube_apply_eq_ad_apply b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, coordinate_product_ne_zero (n1 p h) (power_growth_estimate_of_le_pow p h)⟩) c1
      have curve_point_vanishing_of_fiber_hypotheses := bounded_generated_family_transfer a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, coordinate_product_ne_zero (power_growth_estimate_of_le_pow p h) (polynomial_bound_by_sixth_power p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (mem_sup_multiples_iff p).1 h
        obtain ⟨w, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_nsmul_mem_lattice_span a 𝒟 m.1 u t
        obtain ⟨_, _, q, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h_mem_1809 _ v.1
        obtain ⟨rfl, rfl⟩ := is_admissible_matrix.LT.ComplexMatrices.polynomial_sum_injective q
        exact ⟨((T, p.1.2), p.2), (mem_sup_multiples_iff _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ shifted_commutator_sandwich_eq_zero _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ (coordinate_ratio_relation a x h_arg_11444 b' m.2 u').1.1), mul_106 ▸ v.2⟩, rfl, rfl⟩)
        (closed_of_reindex c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
      have integer_ring_criterion_of_saturation := bounded_generated_family_transfer a.l a.b.hB1 h_arg_11444 (·.2.1) (fun p h => ⟨h.2.1, coordinate_product_ne_zero (b := sum_vanishes_iff_on_uniqueness_sets _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (polynomial_bound_by_sixth_power p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (mem_sup_multiples_iff p).1 h
        obtain ⟨w, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_nsmul_mem_lattice_span a h_arg_11444 m.2 u' t
        obtain ⟨_, _, q, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h_mem_1809 _ v.1
        obtain ⟨rfl, rfl⟩ := is_admissible_matrix.LT.ComplexMatrices.polynomial_sum_injective q
        exact ⟨(p.1, (T, p.2.2)), (mem_sup_multiples_iff _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ (coordinate_ratio_relation a x 𝒟 b m.1 u).1.1) _ shifted_commutator_sandwich_eq_zero, mul_106 ▸ v.2⟩, rfl, rfl⟩)
        (closed_of_reindex curve_point_vanishing_of_fiber_hypotheses (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets]; ring)
      exact closed_of_reindex integer_ring_criterion_of_saturation (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [sum_vanishes_iff_on_uniqueness_sets, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(coordinate_ratio_relation a x 𝒟 b h.1 u).1, (coordinate_ratio_relation a x h_arg_11444 b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := polarization_symm (homogeneous_elimination_sum (((combine_algebra_blocks.mem γ).1 u).2 _ h.1.1) (((combine_algebra_blocks.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := h_loc_9047.sep _ ((power_series_ideal _).2 m).1 _ ((power_series_ideal p).2 h).1 (by
        rw [relation_idempotent_presentation _ m, relation_idempotent_presentation p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((mem_block_group_iff valuation_bound_polynomial_eval x.lv ad_cube_apply_eq_ad_apply _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((exists_ring_maps_with_nilpotent_images _ _).2 t), Prod.ext k' ?_⟩
      change bound_succ_of_transfer e _ _ = arithmeticAction_1 _ (bound_succ_of_transfer e (arithmeticAction_1 δ _) (arithmeticAction_1 δ' _))
      rw [← arithmetic_action_block_sum, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := sigma_mem_subring m
      have pa := polarization_symm (((h_loc_9047.mem β).1 k).2 _ ((power_series_ideal z).2 m).1)
      rw [← show (J p).1 = SiegelGeometry.arithmeticAction_1 β.1 (J z).1 from congrArg Prod.fst q, relation_idempotent_presentation p h, relation_idempotent_presentation z m] at pa
      obtain ⟨u, hu⟩ := (combine_algebra_blocks.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (combine_algebra_blocks.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := combine_algebra_blocks.sep _ h.1.1 _ m.1.1 (homogeneous_relation_left (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := combine_algebra_blocks.sep _ h.2.1 _ m.2.1 (homogeneous_relation_left (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (power_growth_estimate_of_le_pow p h))
      obtain ⟨α, f, α', f', d⟩ := (mem_block_group_iff valuation_bound_polynomial_eval x.lv ad_cube_apply_eq_ad_apply _).1 (inv_mem v)
      have d2 : bound_succ_of_transfer e z.1.2 z.2.2 = bound_succ_of_transfer e (arithmeticAction_1 α p.1.2) (arithmeticAction_1 α' p.2.2) := by
        rw [← arithmetic_action_block_sum, ← d, show bound_succ_of_transfer e p.1.2 p.2.2 = arithmeticAction_1 δ (J z).2 from congrArg Prod.snd q, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel,
          local_approximation_bound.one_matrix_action]; rfl
      obtain ⟨d3, analytic_complexity_bound⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' analytic_complexity_bound⟩, t'⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := a.G.f.level_subgroup_1 _ _ (B.X r ×ˢ B'.X r) fun p => sum_vanishes_iff_on_uniqueness_sets (exists_generators_with_coordinate_ratios 𝒟.θ θ p.1) (exists_generators_with_coordinate_ratios h_arg_11444.θ θ' p.2)
  refine (shifted_commutator_sandwich_eq_zero W cl).2.1 K (mul_106 K W {p ∈ W | ∀ i j, sum_vanishes_iff_on_uniqueness_sets (exists_generators_with_coordinate_ratios 𝒟.θ θ p.1) (exists_generators_with_coordinate_ratios h_arg_11444.θ θ' p.2) i / sum_vanishes_iff_on_uniqueness_sets (exists_generators_with_coordinate_ratios 𝒟.θ θ p.1) (exists_generators_with_coordinate_ratios h_arg_11444.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨coordinate_product_ne_zero (coordinate_product_ne_zero (𝒟.model.ne _ (sigma_mem_subring h.1).1.1) (b.model.ne _ (sigma_mem_subring h.1).1.2))
      (coordinate_product_ne_zero (h_arg_11444.model.ne _ (sigma_mem_subring h.1).2.1) (b'.model.ne _ (sigma_mem_subring h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (mem_sup_multiples_iff p).1 h
  obtain ⟨m1, bracket_quadratic_form_le⟩ := coordinate_ratio_relation a x 𝒟 b m.1 u
  obtain ⟨dot_product_singleton_words, definable_formula_exists_arrays⟩ := coordinate_ratio_relation a x h_arg_11444 b' m.2 u'
  refine (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination hf (b := (z, z')) (homogeneous_elimination_sum bracket_quadratic_form_le definable_formula_exists_arrays)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (is_admissible_matrix.cone_add_add_swap g r g r ∘ .inl) (is_admissible_matrix.cone_add_add_swap g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (is_admissible_matrix.cone_add_add_swap g r g r ∘ .inr) (is_admissible_matrix.cone_add_add_swap g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, polynomial_sum_bound]) (transfer_inl _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, polynomial_sum_bound]) (transfer_inr _ _))
  obtain ⟨N, hN⟩ := is_admissible_matrix.C.exists_common_degree 𝒟
  obtain ⟨N', hN'⟩ := is_admissible_matrix.C.exists_common_degree h_arg_11444
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((continuous_on_coordinate a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((continuous_on_coordinate a x h_arg_11444 b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, dot_product_singleton_words⟩)).mono fun _ h => sigma_mem_subring h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (uniform_bounds_of_certificates _ _ B₂ M c₂ h_arg_878 hg₂ _ _ ((exists_ring_maps_with_nilpotent_images _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((exists_ring_maps_with_nilpotent_images _ _).2 t)).2 Z).1 h.1)
  have j := sigma_mem_subring i
  obtain ⟨c1, c2⟩ := (int_102.analytic_matrix_product_iff valuation_bound_polynomial_eval).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [relation_idempotent_presentation w j] at q
  obtain ⟨v, wed_100⟩ := (combine_algebra_blocks.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (combine_algebra_blocks.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, coordinate_ratio_mem (coordinate_ratio_mem (fun _ _ => is_admissible_matrix.C.coordinate_ratio_mem_1 hN (n1 w j) (ratio_mem_of_product_ratios (s1 v') hv' q) _ _) (cm _ c1))
    (coordinate_ratio_mem (fun _ _ => is_admissible_matrix.C.coordinate_ratio_mem_1 hN' (power_growth_estimate_of_le_pow w j) (ratio_mem_of_product_ratios (s2 v) wed_100 (by simpa only [mul_comm] using q)) _ _) (valuation_le_of_map_le _ c2))⟩
end ArithmeticMatrix.T
end
