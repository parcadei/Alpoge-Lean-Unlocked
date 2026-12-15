module

public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma eval_binary_difference_product_1 {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (rational_integral_polynomial.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [rational_integral_polynomial]

private lemma generic_coordinate_zero :
    rational_binary_coordinate 0 = base_field_element * (base_field_element - 1) := by
  refine (eval_binary_difference_product_1 (A := rational_proper_integral_scheme.K)
    (fun i => function_field_coordinates i / function_field_coordinates 0)).trans ?_
  change (1 : rational_proper_integral_scheme.K) / 1 * (base_field_element / 1) * (base_field_element / 1 - 1 / 1) = _
  ring

private lemma generic_function_at_ideal_point (h_loc_5482 : standard_chart_coordinate_section)
    (y : base_scheme_1) (hy : y ∈ arithmetic_ideal_sheaf.support)
    (s : base_scheme_1.presheaf.stalk y)
    (hs : algebraMap (base_scheme_1.presheaf.stalk y) base_scheme_1.functionField s =
      generic_rational_function) :
    (base_scheme_1.residue y).hom s * ((base_scheme_1.residue y).hom s - 1) = 0 := by
  have h_loc_84 : y ∈ standard_chart 0 := (integrality_criterion y).1.2 ⟨s, hs⟩
  obtain ⟨h, hlo_136, h_loc_18476⟩ := h_loc_5482 0
  have hh : h ∈ arithmetic_ideal_sheaf.ideal (affine_chart 0) := by
    rw [hlo_136]
    exact Ideal.subset_span rfl
  have house_zero_2 := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := affine_chart 0) h_loc_84).1 hy
  have h_loc_6260 : ¬ IsUnit (base_scheme_1.presheaf.germ (standard_chart 0) y h_loc_84 h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 house_zero_2 h hh
      ((Scheme.mem_basicOpen base_scheme_1 h y h_loc_84).2 hu)
  have hg : base_scheme_1.presheaf.germ (standard_chart 0) y h_loc_84 h = s * (s - 1) := by
    apply IsFractionRing.injective (base_scheme_1.presheaf.stalk y)
      base_scheme_1.functionField
    rw [h_loc_18476, generic_coordinate_zero, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (base_scheme_1.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_loc_6260)

theorem integer_ring_algebra_criterion : tower_intermediate_field_height_condition := by
  intro h_loc_5482 F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (rational_proper_integral_scheme.X.residue P.pt).hom s *
      ((rational_proper_integral_scheme.X.residue P.pt).hom s - 1) = 0 :=
    generic_function_at_ideal_point h_loc_5482 P.pt hmem s hs
  have com_102 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at com_102
  rcases mul_eq_zero.1 com_102 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end w_arith.V.SchemeSetting_1
