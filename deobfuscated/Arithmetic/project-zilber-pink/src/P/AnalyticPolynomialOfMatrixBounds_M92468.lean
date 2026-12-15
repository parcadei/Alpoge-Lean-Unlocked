import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem analytic_polynomial_of_matrix_bounds_1 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (b : ComplexMatrixHypotheses) : normalized_witness_ratio_conditions := fun g => ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (b.module_compatibility g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ p') → D.map_aeval_eq_zero_of_ker_le p' ⊆ D.map_aeval_eq_zero_of_ker_le p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, mem_of_closed_of_elimination (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.adm_100 g r M c 𝒯 hg).fin
  have sp : ∀ γ, laurent_series_compatible γ → ∀ p ∈ theta_coordinate_value_pow_four_transform g r, D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 p) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p := fun γ hγ p hp => by
    rw [dist_le_of_observable_family_close.map_aeval_eq_zero_of_ker_le, ← ((transfer_lie_bounds G l hγ (witt_lift_action_compatible G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (admissible_inv l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l h3) hγ h2.1, ← matrix_mul_action_eq_comp_apply G l hγ (germ_computable_of_mem l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← matrix_mul_action_eq_comp_apply G l (germ_computable_of_mem l h1) hγ h2.1, ← matrix_mul_action_eq_comp_apply G l hγ (germ_computable_of_mem l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨W, a1, mem_of_closed_of_elimination a1.1 a2 hp (polarization_symm e),
    a3, le_one_sub_inv_mul, e' ▸ iterate_two_pow_le_ack⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (polarization_symm e))), fun γ hγ =>
      ⟨(closed_of_laurent_compatible G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ?_⟩⟩
  have hi := admissible_inv l hγ
  obtain ⟨-, evr_100, blm_100⟩ := closed_of_laurent_compatible G b hg D hi a1.1
  refine ⟨_, evr_100 a1, ⟨_, a2, inverse_action_action G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    le_one_sub_inv_mul.trans blm_100.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, inverse_action_action G l hγ (closed_subset hV h.1)]
    exact h.1
  · have h := closed_subset a1.1 hT
    have := iterate_two_pow_le_ack T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((closed_of_laurent_compatible G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (closed_of_laurent_compatible G b hg D hγ (cl p hp)).2.2 blm_100.symm)

theorem polynomial_complexity_of_adjoint_translation (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (nb : matrix_submodule_compatibility) : theta_locus_cardinality_criterion := fun g => ThresholdIndexedPath.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : WittCoordinateLift (g + r) → WittCoordinateLift (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_arg_9587 : Lie (g' + r'),
        (∀ T, SmallRangeSequence h_arg_9587 (β T) ↔ SmallRangeSequence 𝔥 T) ∧ ∀ N, PolynomialExpressionBound 𝔥 N → PolynomialExpressionBound h_arg_9587 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = cone_add_add_swap 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [cone_add_add_swap]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := WittCoordinateLift 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h2 p hp
  obtain ⟨γ, evr_100, T, blm_100, rfl⟩ := iterate_ack_le_higher_ack.le (mem_orbit_closure_of_mem _ (mem_analytic_sequence_of_transform _ (closed_subset hV a1)))
  obtain ⟨𝔨, def_100⟩ := exists_rational_local_matrix_data G γ 𝔥
  obtain ⟨par_102, -, auxiliary_height_bound⟩ := transfer_lie_bounds G l (germ_computable_of_mem l evr_100) def_100
  obtain ⟨-, polynomial_matrix_data_1, ideal_polynomial_data, -⟩ := auxiliary_height_bound T blm_100.1
  obtain ⟨h_arg_9587, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (polynomial_sum_bound 0) (fun T i j => by simp [e, polynomial_sum_bound]) 𝔨
  replace polynomial_matrix_data_1 := polynomial_matrix_data_1 (le_one_sub_inv_mul.mem_auxiliary_sequence_of_small_range.1 blm_100)
  refine ⟨a1, a2, h_arg_9587, (c1 _).2 polynomial_matrix_data_1, c2 _ (homogeneous_bound_prod_pow (par_102 _ iterate_two_pow_le_ack) a3), fun T' _ h => ?_⟩
  obtain ⟨T', curve_point_vanishing_of_fiber_hypotheses, rfl⟩ := ideal_polynomial_data.ge (polynomial_matrix_data_1.mem_auxiliary_sequence_of_small_range.2 ((c1 _).1 h))
  exact iterate_ack_le_higher_ack.ge ⟨γ, evr_100, T', le_one_sub_inv_mul.chart_fiber_eq (le_one_sub_inv_mul.mem_auxiliary_sequence_of_small_range.1 blm_100) ▸ curve_point_vanishing_of_fiber_hypotheses, rfl⟩
end is_admissible_matrix
