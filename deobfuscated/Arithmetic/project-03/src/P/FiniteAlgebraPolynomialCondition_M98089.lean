module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct

theorem finite_algebra_polynomial_condition_1 : polynomial_specialization_condition_31 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_loc_11149 hμ s z hz E j l
  set v := coordinate_estimate_map B F.coord F.origin F.order s
  set p : local_sq_error_cutoff_estimate B F.coord (F.order + 2) :=
    ⟨_, π.polynomial_eq_1.mem_error_cutoff_succ F.selected_coordinate_ne_zero_of_minor_ne_zero E j F.origin s.2⟩
  have wed_100 : ((v : witt_transform_of_linear_independent B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.polynomial_eq_1.minor π.base • coordinate_estimate_map B F.coord F.origin _ p =
      ∑ i, π.exists_nonzero_coeff_expansion E j i • 𝒟.coordinate_derivations_1 i v := by
    apply Subtype.ext
    have hw := h_loc_11149.2.2.2.2.2.2
    simp only [Algebra.smul_def, CompatibleCoordinateModel.exists_nonzero_coeff_expansion, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.polynomial_eq_1 π.injective).1 π.base E j]
    simp [coordinate_estimate_map, p, wed_100, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.selected_coordinate_ne_zero_of_minor_ne_zero _))]
  rw [hμ.2 E j l (𝒟.translation_linear_map z) ((1 : T) ⊗ₜ[B] p)]
  · simp [base_change_functional, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.translation_linear_map z : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.coordinate_derivations_1 i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← h_loc_11149.2.1, 𝒟.action_red, h_loc_11149.2.1]
    simp only [hd, base_change_coordinate_map, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
