import P.ExistsFiniteFiberOffExceptionalSet_M30047
import P.NaturalScalarFamilyCondition_M31695
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.SemilinearDegreeTransfer_M63646
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.Adj_100
open finite_scale_index PeriodDomainRepresentation Matrix finite_scale_index.fib_100.int_102

theorem arithmetic_image_analytic_locus (x : LieHeightHypotheses) {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 1) (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) :
    D.SmallRangeSequence U y ↔ D.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) := by
  have f : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ U y, D.SmallRangeSequence U y → D.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) := fun γ h U y a =>
    let n := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action (((x.lv D 1).1 γ).1 h).1 (local_approximation_bound.lie_compatible_of_small_range a)).1
    ⟨n.1, n.2.1, local_approximation_bound.mem_residue_set_map a.2.2⟩
  have i : inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [fib_100.inverse_action_action, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem matrix_bound_of_analytic_polynomial (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (t : hypersurface_action_compatibility) : matrix_submodule_condition_2 := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, dot_product_singleton_words, -⟩ := a.l.analytic_continuity_1 g r g r
  obtain ⟨β, evr_100, -, blm_100⟩ := dot_product_singleton_words 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨h_arg_9587, exists_alg_equiv_of_fixed_values⟩ := is_admissible_matrix.exists_rational_local_matrix_data a.G β 𝔥
  have k : ∀ s, ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound s T) ↔ is_admissible_matrix.SmallRangeSequence h_arg_9587 (is_admissible_matrix.polynomial_sum_bound s (SiegelGeometry.arithmeticAction_1 γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((is_admissible_matrix.transfer_lie_bounds a.G a.l evr_100 exists_alg_equiv_of_fixed_values).2.2 _ h.1).2.1 h
      rwa [blm_100 s ((m1 _ _).1.1 h.1).1 T hT, is_admissible_matrix.one_matrix_action] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := blm_100 s s0 T hT
      rw [is_admissible_matrix.one_matrix_action] at e
      have := ((is_admissible_matrix.transfer_lie_bounds a.G a.l (is_admissible_matrix.admissible_inv a.l evr_100) (is_admissible_matrix.rational_and_local_matrix_data_symm β exists_alg_equiv_of_fixed_values)).2.2 _ h.1).2.1 h
      rwa [← e, is_admissible_matrix.inverse_action_action a.G a.l evr_100 ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := is_admissible_matrix.admissible_inv a.l hγ
  have k' : ∀ s, ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.SmallRangeSequence 𝔥 (is_admissible_matrix.polynomial_sum_bound s (SiegelGeometry.arithmeticAction_1 γ⁻¹.1 T)) ↔ is_admissible_matrix.SmallRangeSequence h_arg_9587 (is_admissible_matrix.polynomial_sum_bound s T) := fun s T hT => by
    have := is_admissible_matrix.inverse_action_action a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, arithmeticAction_1 ε (fib_100.thi_100 e₂ p q) = fib_100.thi_100 e₂ p (arithmeticAction_1 η q) := fun p q => by rw [frame_action_compatibility e, local_approximation_bound.one_matrix_action]
  have l1 : ε ∈ E₂.norm_kronecker_eq_mul 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e₂ z
    rw [e, block_diagonal_mul_vec_1, pd.1, pd.1, block_diagonal_adjoint_mul, block_diagonal_adjoint_mul, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := exists_frame_coordinates e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (local_approximation_bound.aeval_mem_valuation_subring_2 h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := exists_frame_coordinates e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨h_arg_9587, G.map (inv_height_bound_iff_mul_mem ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((is_admissible_matrix.transfer_lie_bounds a.G a.l i ((a.l.analytic_matrix_condition_3 g r _
      ((a.l.group_field_condition g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [arithmetic_image_analytic_locus x l1, ac, (h2 z hz).2]
end ArithmeticMatrix.Adj_100
