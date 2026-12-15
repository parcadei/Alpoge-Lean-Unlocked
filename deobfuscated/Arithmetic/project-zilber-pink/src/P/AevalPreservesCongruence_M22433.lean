import P.ReindexSigmaOfAdmissible_M96702
import P.ExistsNonzeroMinorAndLargerVanish_M24906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial
open polynomial_differentiation_condition_1.J (filtered_section_inf field_tower_polynomial_criterion)
variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : finite_scale_index.F.CanonicalHeights_1) (bounded_aeval_int : absolute_value_hypothesis) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (ho : RationalBoxApproximation.analytic_differential_condition_7)
open analytic_matrix_data.PolynomialExpansion_8 (generated_le_of_subset exists_level_multiple_for_transform automorphic_transform_congr)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open AckermannBounds_1 K.P

omit [Fintype κ] in
theorem tensor_action_mul_1 {x : κ → ℂ} {c : ℂ} (h : EventuallyRingHom Z x) (n : c ≠ 0) : EventuallyRingHom Z fun i => c * x i :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => (mul_eq_zero.1 (congrFun e i)).resolve_left n), s * c⁻¹, mul_ne_zero a (inv_ne_zero n), fun i => by
    rw [mul_assoc, inv_mul_cancel_left₀ n]; exact b i⟩
theorem aeval_preserves_congruence {G : Matrix (Fin r) (Fin r) ℝ} {y : Fin r → ℝ} (z : ContainsSpecialLinear_1 Z) (l : r ≤ Z) (a : dependent_automorphy_entries ℝ Z G) (b : dependent_automorphy_entries ℝ Z y) :
    dependent_automorphy_entries ℝ (A 1 Z) (G *ᵥ y) :=
  have : ScaleDominates (det_102 z) r 0 := ⟨l⟩
  have : BoundedProjectionData ℝ (det_102 z) G 0 := ⟨a⟩
  have : BoundedProjectionData ℝ (det_102 z) y 0 := ⟨b⟩
  valuation_parameter_mono (K.exists_uniform_bound_of_small_sq_integral (det_102 z) 99) (special_linear_bound_aux z 99)
variable (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4)
include lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1
theorem filtered_coefficients_arithmetic_action {γ : matrix_transformation_group D.n} {y} (z : ContainsSpecialLinear_1 Z) (n : D.n ≤ Z) (h : γ ∈ D.norm_kronecker_eq_mul M) (s : ∀ i j, |γ.1 i j| ≤ Z) (c : FilteredCoefficientConditions D Z y) :
    FilteredCoefficientConditions D (A 1 Z) (arithmeticAction_1 γ y) := by
  obtain ⟨-, -, a, b, -⟩ := lie_compatible_arithmetic_action D D _ _ y ((lv D 3).2 γ (admissible_of_mem_level h))
    (L.lie_compatible_of_small_range (count_le_succ_height_mul_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.1)
  rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = L.exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨((polynomial_continuity_condition_holds_1 D).2.1 _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv h c.1.1)).2 ((congrArg (D.dyadic_quadratic_valuation_bound · _) b).trans (a.trans (((polynomial_continuity_condition_holds_1 D).2.1 y c.1.1).1 c.1))),
    aeval_preserves_congruence z n (fun x => exists_int_eq_coordinate (s x.1 x.2.1) (le_trans (by decide) z)) c.2⟩
include bounded_aeval_int it ho
theorem upper_half_plane_action_of_period_eq (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (g : GradedFractionGenerators F) : complex_tuple_arithmetic_condition F := fun D R q B b M w r η m l u v γ h => by
  have z : ContainsSpecialLinear_1 B := le_trans q.sd.1 b
  have a1 := indicator_transform_le_smul g B
  have a2 := indicator_transform_le_smul g (F B)
  have a3 := indicator_transform_le_smul g (F (F B))
  have le_one_sub_inv_mul := indicator_transform_le_smul g (F (F (F B)))
  have integral_polynomial_instance : ∀ i, D.OrthogonalTripotentDecomposition M w (η · i) := fun i => by
    have := (u.2.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
    rwa [mul_one] at this
  have iterate_bound_of_small_index : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := generated_le_of_subset m.2.1
  obtain ⟨δ, t1, t2, matrix_submodule_bound_combined⟩ : ∃ δ ∈ D.norm_kronecker_eq_mul 3, γ * δ⁻¹ ∈ D.norm_kronecker_eq_mul M ∧ ∀ i j, |δ.1 i j| ≤ F B :=
    let ⟨t, a, _, c⟩ := (q.gen B b M m).2 γ⁻¹ (generated_le_of_subset (one_dvd 3) (inv_mem h))
    ⟨t⁻¹, inv_mul_cancel_right t⁻¹ γ ▸ mul_mem (iterate_bound_of_small_index c) h, inv_mem_iff.1 (by rwa [_root_.mul_inv_rev, inv_inv]), fun i j => (a i j).2⟩
  have lie_generators_eq_smul : ∀ β y, (fun i => analytic_on_complex_ball.height_estimate_of_quartic_duplication D β w (η · i) y) = fun i => (D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D β) y ^ w)⁻¹ * η (arithmeticAction_1 β y) i := fun β y =>
    funext fun i => div_eq_inv_mul _ _
  have : ScaleDominates (det_102 z) w 0 := ⟨le_trans (by omega) l⟩
  have z' : 65536 ≤ B := z
  obtain ⟨τ, P, -, hP⟩ := differential_height_decomposition lv bounded_aeval_int it ho (Z := F (F (F (F B)))) (j := 1) (f := fun y i => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ w (η · i) y) m.1
    (le_trans z (by omega)) (by rw [Fintype.card_fin]; omega) u.2 
    (fun i => by rw [mul_one]; exact ((uniform_bound_self_adjoint_integral_matrix D).2.2 _ _ _ (admissible_of_mem_level h)).2.1 _ (integral_polynomial_instance i))
    ⟨by simpa using u.2.1, fun j φ a => by
      rw [mul_one] at a
      obtain ⟨P, p1, p2⟩ := (u.2.2 j φ).1 ⟨a.1, fun β e => a.2 β (iterate_bound_of_small_index e)⟩
      refine (hb p1).imp fun C c y e => le_of_eq_of_le (congrArg _ ?_) (c _)
      simp only [lie_generators_eq_smul]
      rw [hom p1, ← p2 _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv h e), ← exists_level_multiple_for_transform cn a h e, analytic_on_complex_ball.height_estimate_of_quartic_duplication, inv_pow, ← pow_mul, div_eq_inv_mul]⟩
    (fun k e _ => torsion_vanishing_of_degree_bound lv g q b m (e.trans (uniform_lie_comparison g (bound_of_contains_special_linear z _)))) fun y c => ⟨c.1.1, (v _ (by omega) y c).mono le_one_sub_inv_mul, by
      rw [← funext fun i => automorphic_transform_congr cn (integral_polynomial_instance i) t1 t2 c.1.1, lie_generators_eq_smul]
      exact tensor_action_mul_1 (v _ (by omega) _ ((filtered_coefficients_arithmetic_action lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 (le_trans z (by omega)) (q.sd.2.1.1.trans (by omega)) t1
        (fun i j => (matrix_submodule_bound_combined i j).trans (Nat.cast_le.2 a2)) c).mono (uniform_lie_comparison g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (admissible_of_mem_level t1) c.1.1).1))⟩
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, (∀ i a, is_dependent_over_set (A 4 (F (F (F (F B))))) (N i a)) ∧
      ∀ y ∈ D.X, ∀ i, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ w (η · i) y = ((τ • N) *ᵥ η y) i :=
    ⟨fun i a => (P i).coeff (.single a 1), fun i a => (hP i).2.1 _, fun y e i => ((hP i).2.2 y e).trans (by
      rw [homogeneous_gluing_base_change (hP i).1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n, ∀ y ∈ D.X, ∀ i, analytic_on_complex_ball.height_estimate_of_quartic_duplication D (γ ^ n) w (η · i) y = ((τ • N) ^ n *ᵥ η y) i := fun n => by
    induction n with
    | zero => exact fun y e i => by rw [pow_zero, pow_zero, one_mulVec]; exact exists_level_multiple_for_transform cn (integral_polynomial_instance i) (one_mem _) e
    | succ n ih =>
      intro y e i
      rw [pow_succ, ← analytic_matrix_data.K.pullback_pullback_apply cn _ h e, analytic_on_complex_ball.height_estimate_of_quartic_duplication, ih _ (RationalBoxApproximation.matrix_action_mem_of_maps_le lv h e), pow_succ, ← mulVec_mulVec, ← funext (power_growth_estimate_of_le_pow y e)]
      simp only [analytic_on_complex_ball.height_estimate_of_quartic_duplication, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  obtain ⟨n, n0, padic_value_prime_zpow, nm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (field_tower_polynomial_criterion lv m.1).2.1.ne' h
  have dt := congrArg det (show (τ • N) ^ n = 1 from Matrix.ext fun i a => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 u.1 (((τ • N) ^ n - 1) i) (funext fun y => (Finset.sum_apply _ _ _).trans
      ((congrFun (sub_mulVec _ _ (η y)) i).trans (sub_eq_zero.2 ((exists_uniform_valuation_bound_of_is_algebraic n y y.2 i).symm.trans
        ((exists_level_multiple_for_transform cn (integral_polynomial_instance i) nm.1.1 y.2).trans (congrFun (one_mulVec _) i).symm))))) a))
  rw [det_pow, det_smul, det_one, Fintype.card_fin] at dt
  replace padic_value_prime_zpow := padic_value_prime_zpow.trans ((field_tower_polynomial_criterion lv m.1).2.2.trans (reindex_sigma_of_admissible g (height_growth_bounds_mono q.sd b) m))
  have iterate_two_pow_le_ack := AdjointGeneratingTriple.le_expanded_bound_of_level_le 4 (F (F (F (F B))))
  have e : A 5 (A 4 (F (F (F (F B))))) ≤ F^[9] B := (scale_add _ _ _).trans_le ((g.le _).trans (map_mul_eq_trace_mul g (j := 5) (k := 9) (by omega) B))
  generalize A 4 _ = Y at n1 iterate_two_pow_le_ack e
  have y : ContainsSpecialLinear_1 Y := le_trans z (by omega)
  refine ⟨τ • N, fun i a => ?_, power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (det_102 y) r 0 := ⟨show r ≤ Y by omega⟩
  have : ScaleDominates (det_102 y) n 0 := ⟨show n ≤ Y by omega⟩
  have : BoundedProjectionData ℂ (det_102 y) N 0 := ⟨fun x => n1 x.1 x.2.1⟩
  have chart_linear_comp_eq_transition : GeneratedDegreeBound ℂ ((det_102 y).arithmetic_function_family_of_intertwining 99) fun p : Unit × ℂ => (p.2 ^ r * N.det) ^ n - 1 := exi_101 _ 99
  have : BoundedProjectionData ℂ (coordinate_row_pairing y) τ 2 := ⟨valuation_parameter_mono (box_parametrization_principle.weighted_vanishing_transfer.1 Unit ℂ _ ((det_102 y).definable_vector_combination 99) (Nat.zero_le _) (o097893 _ _ 99) () τ (·.elim)
    (projector_data_of_specialized_root chart_linear_comp_eq_transition (sub_eq_zero.2 dt) ⟨0, by simp [i.pos.ne', n0.ne']⟩)) ((monotone_bound 1 (special_linear_bound_aux y 99)).trans_eq (scale_add 1 1 Y))⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing y) (N i a) 0 := ⟨fun _ => n1 i a⟩
  have := K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (coordinate_row_pairing y) 5 (b := τ * N i a)
  exact is_dependent_over_set_mono (this ()) e

end PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
