import P.ExistsPositiveTraceRatio_M89270
import P.UniformLieComparisonHolds_M56286
import P.PolynomialMatrixAnalyticProperty_M78907
import P.MatrixConditionOfTrace_M03261
import P.ExistsMatrixEntryBoundOfTraceLe_M22545

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.SiegelIntegrality
open SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties Polynomial IntermediateField
theorem matrix_bound_le_polynomial_bound (k R : ℕ) : PolynomialMatrix_4.E k R ≤ A k R := by
  have t : ∀ x j, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [PolynomialMatrix_4.refinement_succ_eq_mul, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [PolynomialMatrix_4.growth_succ_1, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem exists_unique_controlled_labelling {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem exists_perm_iff_constant_on_classes (g M : ℕ) : Fintype.card (Equiv.Perm (FiniteRelationWitnesses g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem mul_vec_mem_ideal {g R : ℕ} (h : g + g ≤ R) : Fintype.card (power_series_order_ideal g) ≤ R := by simpa using h
variable [Sc]
theorem determinant_equations_of_extension {S : BoundedCoefficientFamily} {β : Type} {F : β → BoundedCoefficientFamily} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (PolynomialMatrix_4.E j R) ∧ P c) : determinant_product_equations S (Nat.add j 2) F P :=
  .to_lang_silverman_variety o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (matrix_bound_le_polynomial_bound j R), x.2⟩
theorem determinant_product_equations_of_pos (g : ℕ) (c : ℝ) (hc : 0 < c) : determinant_product_equations ((WeightedIrreducibilityBounds g).eve_100 (Moc_103 c)) 4 Moc_103 (norm_sq_mul_pow_le_sum_of_squares fun h : binary_relation_polynomials => h g c hc) :=
  determinant_equations_of_extension 2 (binary_polynomial_relations g c hc) fun R b s => (polynomial_matrix_criterion_2 g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem det_102 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    determinant_product_equations ((WeightedIrreducibilityBounds (Fintype.card κ)).eve_100 (Moc_103 c)) 7 WeightedIrreducibilityBounds (norm_sq_mul_pow_le_sum_of_squares fun h : obs_100 => h κ c hc) :=
  determinant_equations_of_extension 5 (arithmetic_polynomial_estimate κ c hc) fun R b s => let ⟨C, l, h⟩ := polynomial_specialization_condition_holds_6 κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem determinant_product_equations_of_fintype (κ : Type) [Fintype κ] [DecidableEq κ] : determinant_product_equations (WeightedIrreducibilityBounds (Fintype.card κ)) 4 WeightedIrreducibilityBounds (norm_sq_mul_pow_le_sum_of_squares fun h : MatrixSubmoduleGeometry.polynomial_identity_property_1 => h κ) :=
  determinant_equations_of_extension 2 (MatrixSubmoduleGeometry.Z.determinant_product_equations_of_fintype MatrixSubmoduleGeometry.intertwine_and_conjugate_hom MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action κ) (MatrixSubmoduleGeometry.Z.matrix_condition_of_maximal_difference MatrixSubmoduleGeometry.intertwine_and_conjugate_hom κ)
theorem determinant_bounds_of_local_subgroups (o : valuation_normalization_condition) (g : ℕ) (c : ℝ) (hc : 0 < c) : determinant_product_equations ((WeightedIrreducibilityBounds g).eve_100 (Moc_103 c)) 15 WeightedIrreducibilityBounds (norm_sq_mul_pow_le_sum_of_squares fun h : valuation_normalization_condition => h g c hc) :=
  determinant_equations_of_extension 13 (o g c hc) fun R b s => matrix_condition_of_trace lie_trace_nondegenerate polynomial_matrix_analytic_property g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem integral_base_of_positive_level (h2 : nondegenerate_matrix_conditions) (d : integral_extension_condition_3) (f : MatrixSubmoduleGeometry.constraint_indicator_product) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    determinant_product_equations ((WeightedIrreducibilityBounds M).eve_100 (WeightedIrreducibilityBounds (M ^ (2 * g)))) 3 WeightedIrreducibilityBounds (norm_sq_mul_pow_le_sum_of_squares fun h : finite_place_chordal_distance_properties.multivariate_polynomial_condition_29 => h g M c 𝒯 b hM) :=
  determinant_equations_of_extension 1 (T.integral_base_of_positive_level h2 d f g M c 𝒯 b hM) fun R B s => T.modular_condition_of_indicator_product h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem determinant_equations_of_local_bounds (g : ℕ) (c : ℝ) (hc : 0 < c) : determinant_product_equations ((WeightedIrreducibilityBounds g).eve_100 (Moc_103 c)) 6 Moc_103 (norm_sq_mul_pow_le_sum_of_squares fun h : uniform_lie_comparison => h g c hc) :=
  determinant_equations_of_extension 4 (uniform_lie_comparison_holds g c hc) fun R b s => let ⟨x, η, l, h⟩ := polynomial_matrix_conditions.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem field_tower_polynomial_criterion (bounded_aeval_int : FiniteVariableFamily.absolute_value_hypothesis) (pow_100 : FiniteVariableFamily.valuation_reduction_principle) (g : ℕ) : FiniteVariableFamily.ThresholdIndexedPath (arithmetic_function_family_of_intertwining 2) (WeightedIrreducibilityBounds g) fun M => ∃ 𝒯, SiegelGeometry.Sig_100 g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := pow_100 g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := determinant_equations_of_local_bounds g c hc
  obtain ⟨M₀, m0, l⟩ := bounded_aeval_int g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end PolynomialMethods.FiniteVariableFamily.SiegelIntegrality
