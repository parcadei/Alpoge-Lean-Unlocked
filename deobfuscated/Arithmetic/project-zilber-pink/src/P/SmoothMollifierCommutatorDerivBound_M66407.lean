import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.IntegerMatrixCertificateSpec_M43568
import P.NormalizedWeightCoordinates_M39948
import P.PowMulMemOfSpanMulLe_M64728

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.IntegerMatrix
open finite_scale_index finite_scale_index.L Matrix K
variable {F : ℕ → ℕ}

theorem coordinate_pairing_superadditive {R : ℕ} (b : ContainsSpecialLinear_1 R) (i j : ℕ) : A i ((coordinate_row_pairing b).arithmetic_function_family_of_intertwining j) ≤ (coordinate_row_pairing b).arithmetic_function_family_of_intertwining (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem exists_valuation_parameter (D : IsHypersurfacePresentation) {R : ℕ} (b : ContainsSpecialLinear_1 R) (l : projective_point_field_condition D.L R) : ∃ z ∈ D.X, dependent_automorphy_entries ℝ (A 65 R) z := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing b
  have : EvenHeightInequalities (coordinate_row_pairing b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := exists_bounded_witness_and_card_bound (β := complex_coordinate_condition D.n ℝ) ((coordinate_row_pairing b).definable_vector_combination 30) (o097893 (coordinate_row_pairing b) _ 30) (S := fun y => y ∈ homogeneous_system_of_integral_extension D.L) (unary_relation_complexity_bound (coordinate_row_pairing b) 30) D.mem
  have : K.BoundedProjectionData ℝ (coordinate_row_pairing b) y 35 := ⟨weight_condition_mono a (coordinate_pairing_superadditive b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := operator_relations_of_anticommutation k D.mem
  have m : D.y₀ ∈ prime_quotient_substitution_relations D.L z := (congrArg (· ∈ prime_quotient_substitution_relations D.L z) e).mpr ((exp_ad_preserves_locus ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), weight_condition_mono ((exists_bounded_witness_and_card_bound (β := complex_coordinate_condition D.n ℝ) ((coordinate_row_pairing b).definable_vector_combination 60) (o097893 (coordinate_row_pairing b) _ 60)
    (S := fun z => z ∈ homogeneous_system_of_integral_extension D.L ∧ N.exists_rational_intertwiner_of_weight_vanishing D z = N.exists_rational_intertwiner_of_weight_vanishing D y) (unary_relation_complexity_bound (coordinate_row_pairing b) 60) ⟨k', t⟩).2 (finite_scale_index.R.eventually_polynomial_condition k).countable).1 (coordinate_pairing_superadditive b 5 60)⟩
theorem frame_residual (g : GradedFractionGenerators F) : pol_105 (mem_succ_of_bounded_iteration F) := fun n L R b l J m =>
  (exists_valuation_parameter ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, weight_condition_mono h.2 (generated_subring_le g (n := 99) (by omega) R)⟩

theorem valuation_le_of_map_le {D : IsHypersurfacePresentation} {R b : ℕ} (s : HeightGrowthBounds D R) (l : A 86 R ≤ b) : analytic_differentiation_condition_1 D b := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing s.1
  have : DomainScaleBound (coordinate_row_pairing s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := SeparatingCoordinateFamily.homogeneous_pullback_vanishing D.n
  have o : {v | c * polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings; fun_prop) continuous_const).mem_nhds (by simp [polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors, polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings])
  obtain ⟨q, a, h⟩ := box_parametrization_principle.exists_finite_valuation_neighborhood (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((coordinate_row_pairing s.1).definable_vector_combination 60) (o097893 (coordinate_row_pairing s.1) _ 60) (unary_relation_complexity_bound (coordinate_row_pairing s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.BoundedProjectionData ℚ (coordinate_row_pairing s.1) q 65 := ⟨fun y => AckermannBounds_1.is_dependent_over_set_mono_1 (a y.1) (coordinate_pairing_superadditive s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (cartier_operator_of_perfect_field q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := exists_bounded_witness_and_card_bound (β := complex_coordinate_condition D.n ℝ) ((coordinate_row_pairing s.1).definable_vector_combination 80) (o097893 (coordinate_row_pairing s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (cartier_operator_of_perfect_field q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (cartier_operator_of_perfect_field q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (unary_relation_complexity_bound (coordinate_row_pairing s.1) 80) hx
  replace a' := weight_condition_mono a' (coordinate_pairing_superadditive s.1 5 80)
  replace l := (o097893 (coordinate_row_pairing s.1) ((coordinate_row_pairing s.1).arithmetic_function_family_of_intertwining (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (P.dependent_map Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, weight_condition_mono a' (Nat.le_of_succ_le l),
    Top.U.weighted_submodule_bot_iff.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (cartier_operator_of_perfect_field x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2, h, Top.U.linear_map_comp_zero]
  refine k ψ _ ?_
  rw [ad_mul_vec_eq_neg_swap, u _ ((real_ad_rat _ _).trans ((congrArg cartier_operator_of_perfect_field (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem smooth_mollifier_commutator_deriv_bound (g : GradedFractionGenerators F) : complex_matrix_function_condition (mem_succ_of_bounded_iteration F) := fun _ R _ s l => valuation_le_of_map_le s ((generated_subring_le g (n := 99) (by omega) R).trans l)

end PolynomialMethods.multivariate_polynomial_condition_29.IntegerMatrix
