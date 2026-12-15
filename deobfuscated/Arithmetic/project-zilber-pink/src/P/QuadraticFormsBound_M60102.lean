import P.ScaledFromColsWeightLe_M34315
import P.TrdegOfIndependentCoordinatePolynomial_M54779
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.ValuedSubfields_1
open finite_scale_index Matrix finite_scale_index.polynomial_differentiation_condition_1
open finite_scale_index.W (rational_matrix_bound_2)

theorem den {R m n : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (WeightedIrreducibilityBounds s).p R) : rational_matrix_bound_2 (A 2 R) s :=
  (W.Pol_101.den K.box_parametrization_principle.arithmetic_valuation_condition_holds (iterated_ideal_bounds_iff.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.bound_of_contains_special_linear b _).trans (K.P.le_expanded_bound_of_level_le 1 _)), u.2.2⟩
theorem quadratic_forms_bound {R : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 R) {D : IsHypersurfacePresentation} (s : projective_point_field_condition D.L R) {y v : complex_coordinate_condition D.n ℝ} (h : dependent_automorphy_entries ℝ R y) (h' : dependent_automorphy_entries ℝ R v) : quadratic_forms_eq_sum_embeddings D y v ≤ A 2 R := by
  have : K.EvenHeightInequalities (K.det_102 b) D.L 0 := ⟨s⟩
  have : K.BoundedProjectionData ℝ (K.det_102 b) y 0 := ⟨h⟩
  have : K.BoundedProjectionData ℝ (K.det_102 b) v 0 := ⟨h'⟩
  have a : is_dependent_over_set (A 1 R) (quadratic_forms_eq_sum_embeddings D y v) := AckermannBounds_1.is_dependent_over_set_mono_1 (K.exists_uniform_bound_of_small_sq_integral (K := ℝ) (K.det_102 b) 99 (b := quadratic_forms_eq_sum_embeddings D y v) (by decide) ()) (K.special_linear_bound_aux b 99)
  have := (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (K.ValuedSubfields_1.dependent_map Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem hypersurface_derivative_bound (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : determinant_product_equations ((WeightedIrreducibilityBounds D).eve_100 (coordinate_coefficient_family y)) 4 WeightedIrreducibilityBounds fun K : ℕ => ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1))) ≤ K :=
  .to_lang_silverman_variety (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => quadratic_forms_bound b (height_growth_bounds_iff.1 s.1).2.1 (transport_matrix_bound.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := is_dependent_over_set R) (AckermannBounds_1.exists_int_eq_coordinate (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.exists_rescaled_parameter_bounds b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.exists_rescaled_parameter_bounds b))⟩

end PolynomialMethods.FiniteVariableFamily.ValuedSubfields_1
