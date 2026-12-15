import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.mv_polynomial_continuity_condition.T
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem to_complex_mul (A B : upper_half_plane_relation G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem to_complex_one : toC (1 : upper_half_plane_relation G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem germ_value_mul (A B : upper_half_plane_relation G ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem one_matrix_action (T : WittCoordinateLift G) : upper_half_plane_action 1 T = T := by
  rw [upper_half_plane_action, show (1 : upper_half_plane_relation G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from to_complex_one.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem adjoin_generator_comparison {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem coeff_mul_sub_extremes_mem {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem mul_span_mul_mem {K : Type} [Field K] {s : Set (upper_half_plane_relation G K)} {U : Submodule K (upper_half_plane_relation G K)} (a b : upper_half_plane_relation G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : upper_half_plane_relation G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem complex_mul_mem_mul {𝔩 h_arg_6425 : Lie G} {a b : upper_half_plane_relation G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ h_arg_6425) {X : upper_half_plane_relation G ℂ} (hX : X ∈ exists_uniform_bound_of_small_sq_integral 𝔩) :
    toC a * X * toC b ∈ exists_uniform_bound_of_small_sq_integral h_arg_6425 := mul_span_mul_mem _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [to_complex_mul, to_complex_mul]⟩) hX

theorem projector_formulas_inv {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) : map_matrix_projector_formulas α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem rational_block_conjugate {α A : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (hA : rational_block_condition A) : rational_block_condition (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := projector_formulas_inv h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have abv_100 : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have h_loc_9582 := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at h_loc_9582
  rw [PlaceSpecialization, transpose_mul, transpose_mul, mul_assoc, mul_assoc, abv_100, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← h_loc_9582]
  simp only [mul_assoc]

theorem analytic_growth_of_local_bounds {A : upper_half_plane_relation G ℂ} (h : A.det ≠ 0) (B : Matrix (power_series_order_ideal G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem exists_stacked_period_intertwiner {T T' : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (h' : (exists_homogeneous_of_bounded_polynomial T').det ≠ 0) {a : upper_half_plane_relation (g + r) ℂ}
    (H : transfer_invariant_valuation_predicate T' * a = a * transfer_invariant_valuation_predicate T) : ∃ Y : WittCoordinateLift (g + r), a * stacked_period_matrix T = stacked_period_matrix T' * Y := by
  have h1 : ∀ T : WittCoordinateLift (g + r), stacked_period_matrix T = exists_homogeneous_of_bounded_polynomial T * fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)) := fun T => by
    rw [exists_homogeneous_of_bounded_polynomial, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T := by
    rw [transfer_invariant_valuation_predicate, h1, Matrix.mul_assoc, (analytic_growth_of_local_bounds h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ, a * stacked_period_matrix T = exists_homogeneous_of_bounded_polynomial T' * Y := ⟨_, (analytic_growth_of_local_bounds h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * stacked_period_matrix T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, transfer_invariant_valuation_predicate, Matrix.mul_assoc, (analytic_growth_of_local_bounds h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (analytic_growth_of_local_bounds h' (I • Y)).1, ← this, (analytic_growth_of_local_bounds h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem sandwiched_adjoint_mem {T T' : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (h' : (exists_homogeneous_of_bounded_polynomial T').det ≠ 0) {a b : upper_half_plane_relation (g + r) ℚ} (norm_bound_operator_action : a * b = 1)
    (H : transfer_invariant_valuation_predicate T' * toC a = toC a * transfer_invariant_valuation_predicate T) (H' : transfer_invariant_valuation_predicate T * toC b = toC b * transfer_invariant_valuation_predicate T') {𝔩 h_arg_6425 : Lie (g + r)}
    (hl : ∀ A ∈ h_arg_6425, b * A * a ∈ 𝔩) : dyadic_quadratic_valuation_bound h_arg_6425 T' ≤ dyadic_quadratic_valuation_bound 𝔩 T := by
  obtain ⟨Y, hY⟩ := exists_stacked_period_intertwiner h h' H
  obtain ⟨Y', hY'⟩ := exists_stacked_period_intertwiner h' h H'
  obtain ⟨k, hk⟩ : ∃ k : WittCoordinateLift (g + r), derivation_to_triples T' * toC a = k * derivation_to_triples T := by
    have h1 : derivation_to_triples T' * toC a * stacked_period_matrix T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]; simp
    generalize derivation_to_triples T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [derivation_to_triples, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (derivation_to_triples T * toC (b * A * a) * stacked_period_matrix T) * Y' = derivation_to_triples T' * toC A * stacked_period_matrix T'
  conv_rhs => rw [← adjoin_generator_comparison norm_bound_operator_action A, to_complex_mul, to_complex_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem conjugation_preserves_coordinate_space (h5 : analytic_continuity_condition_1) {T T' : WittCoordinateLift (g + r)} (hT : T' ∈ theta_coordinate_value_pow_four_transform g r) {a b : upper_half_plane_relation (g + r) ℚ} (norm_bound_operator_action : a * b = 1)
    (bounded_aeval_int : b * a = 1) (H : transfer_invariant_valuation_predicate T = toC b * transfer_invariant_valuation_predicate T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ bounded_doubled_coordinates g 𝔲, a * A * b = A) :
    ∀ A ∈ witt_lie_lift 𝔲 T, a * A * b ∈ witt_lie_lift 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (witt_lie_lift 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ witt_lie_lift 𝔲 T') (hB : a * B * b ∈ witt_lie_lift 𝔲 T') => by
        have := (witt_lie_lift 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, coeff_mul_sub_extremes_mem bounded_aeval_int, coeff_mul_sub_extremes_mem bounded_aeval_int, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : witt_lie_lift 𝔲 T ≤ 𝔨)
  · show transfer_invariant_valuation_predicate T ∈ exists_uniform_bound_of_small_sq_integral 𝔨
    rw [H]
    refine complex_mul_mem_mul (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ witt_lie_lift 𝔲 T'
    rw [adjoin_generator_comparison norm_bound_operator_action]
    exact (le_sup_left : subobject_of_weighted_submodule T' ≤ _) hA
  · show a * A * b ∈ witt_lie_lift 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ _) hA

theorem analytic_continuity_of_continuation (h1 : block_coordinate_linearity_and_recovery) (h2 : matrix_translation_half_bound) (h4 : upper_half_plane_action_laws) (h5 : analytic_continuity_condition_1) : analytic_continuity_condition_11 := by
  intro g r α hα
  obtain ⟨hβ, norm_bound_operator_action, bounded_aeval_int⟩ := projector_formulas_inv hα
  have adjoint_mul_initial_eq_zero : toC α * toC α⁻¹ = 1 := by rw [← to_complex_mul, norm_bound_operator_action, to_complex_one]
  have mixed_anticommute : toC α⁻¹ * toC α = 1 := by rw [← to_complex_mul, bounded_aeval_int, to_complex_one]
  have hg : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, upper_half_plane_action α T ∈ theta_coordinate_value_pow_four_transform g r ∧ transfer_invariant_valuation_predicate (upper_half_plane_action α T) = toC α * transfer_invariant_valuation_predicate T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv adjoint_mul_initial_eq_zero]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have h_le_2620 := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at h_le_2620
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ bounded_doubled_coordinates g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [h_le_2620 0 0 0 S (by simp [PlaceSpecialization]), mul_assoc, norm_bound_operator_action, mul_one]
    simp [bilinear_operation_bound]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ bounded_doubled_coordinates g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, adjoin_generator_comparison bounded_aeval_int]
  have hp : ∀ A, rational_block_condition A → algebraic_descent_of_valuation_tests (α * A * α⁻¹) = γ * algebraic_descent_of_valuation_tests A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [h_le_2620 _ a v S a3, mul_assoc, norm_bound_operator_action, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have exists_alg_equiv_of_fixed_values : ∀ 𝔩 h_arg_6425 : Lie (g + r), RationalAndLocalMatrixData α 𝔩 h_arg_6425 ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ h_arg_6425) ∧ ∀ A ∈ h_arg_6425, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 h_arg_6425 => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((adjoin_generator_comparison norm_bound_operator_action A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => adjoin_generator_comparison bounded_aeval_int A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (exists_alg_equiv_of_fixed_values _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (exists_alg_equiv_of_fixed_values _ _).2 ⟨conjugation_preserves_coordinate_space h5 (hg T hT).1 norm_bound_operator_action bounded_aeval_int (by rw [(hg T hT).2, adjoin_generator_comparison mixed_anticommute]) (hu 𝔲),
      conjugation_preserves_coordinate_space h5 hT bounded_aeval_int norm_bound_operator_action (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 h_arg_6425 hc => ?_⟩
  obtain ⟨c1, c2⟩ := (exists_alg_equiv_of_fixed_values _ _).1 hc
  have par : (∀ A ∈ 𝔩, rational_block_condition A) → ∀ A ∈ h_arg_6425, rational_block_condition A := fun h A hA => adjoin_generator_comparison norm_bound_operator_action A ▸ rational_block_conjugate hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ complex_mul_mem_mul c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : laurent_series_compatible δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, exists_derivation_over_algebraic_extension, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have analytic_complexity_bound : exists_derivation_over_algebraic_extension δ⁻¹.1 = (exists_derivation_over_algebraic_extension δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← germ_value_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, extension_map_one])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← adjoin_generator_comparison norm_bound_operator_action A]
    refine mul_span_mul_mem _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, germ_value_mul, germ_value_mul, analytic_complexity_bound, a3, ← mul_assoc,
      mul_assoc (exists_derivation_over_algebraic_extension δ'.1) _ (_ * _), mul_assoc (exists_derivation_over_algebraic_extension δ'.1) (_ * _), adjoin_generator_comparison bounded_aeval_int]
  · rw [hp A (hP A hA.1)]
    refine mul_span_mul_mem _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [coeff_mul_sub_extremes_mem bounded_aeval_int, coeff_mul_sub_extremes_mem bounded_aeval_int, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := complex_mul_mem_mul c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← coeff_mul_sub_extremes_mem mixed_anticommute, ← coeff_mul_sub_extremes_mem mixed_anticommute, ← (hg T hT).2, ← to_complex_mul, ← to_complex_mul, adjoin_generator_comparison norm_bound_operator_action] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact complex_mul_mem_mul c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, norm_bound_operator_action, one_matrix_action]⟩
    have := complex_mul_mem_mul c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, adjoin_generator_comparison mixed_anticommute, ← inv_eq_right_inv mixed_anticommute, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : transfer_invariant_valuation_predicate (upper_half_plane_action α T) * toC α = toC α * transfer_invariant_valuation_predicate T := by rw [(hg T hT).2, mul_assoc, mixed_anticommute, mul_one]
    have le_one_sub_inv_mul : transfer_invariant_valuation_predicate T * toC α⁻¹ = toC α⁻¹ * transfer_invariant_valuation_predicate (upper_half_plane_action α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, mixed_anticommute, one_mul]
    exact le_antisymm (sandwiched_adjoint_mem a1 a2 norm_bound_operator_action a3 le_one_sub_inv_mul c2) (sandwiched_adjoint_mem a2 a1 bounded_aeval_int le_one_sub_inv_mul a3 c1)

end is_admissible_matrix.mv_polynomial_continuity_condition.T
