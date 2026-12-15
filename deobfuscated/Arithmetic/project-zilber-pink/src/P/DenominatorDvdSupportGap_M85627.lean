import P.AevalPreservesCongruence_M22433
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear_1 Z) {P : MvPolynomial σ ℂ}
theorem abs_lie_matrix_entry_le {D : IsHypersurfacePresentation} (s : HeightGrowthBounds D Z) : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : EvenHeightInequalities (det_102 s.1) D.L 0 := ⟨s.2.1⟩
  have := ((box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 s.1) 99 (b := (scaled_mul_mem_filtration D.L ℂ).det) (by decide) ()) (special_linear_bound_aux s.1 99))).2.2.2.2.2.2 (scaled_mul_mem_filtration D.L ℤ).det
    ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem denominator_dvd_support_gap {q : ℚ} (h : is_dependent_over_set Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.P.dependent_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem filtered_coefficients_of_evaluation (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) {D : IsHypersurfacePresentation} {α y} (s : HeightGrowthBounds D Z) (a : D.OrderedFamilyIso D α) (q : IteratedIdealBounds Z α) (c : FilteredCoefficientConditions D Z y) :
    FilteredCoefficientConditions D (A 1 Z) (W.aeval_eq_zero_iff_of_prime_relation α y) := by
  obtain ⟨-, -, e, b, -⟩ := lie_compatible_arithmetic_action D D _ _ y a (L.lie_compatible_of_small_range (count_le_succ_height_mul_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.1)
  exact ⟨((polynomial_continuity_condition_holds_1 D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.dyadic_quadratic_valuation_bound · _) b).trans (e.trans (((polynomial_continuity_condition_holds_1 D).2.1 y c.1.1).1 c.1))),
    ArithmeticCoordinates_1.aeval_preserves_congruence s.1 s.2.1.1 (fun x => K.P.dependent_map (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
