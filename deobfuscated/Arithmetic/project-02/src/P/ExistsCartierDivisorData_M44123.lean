module
public import P.NumberFieldExtensionBound_M32566

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance base_scheme_integral : IsIntegral base_scheme_1 := integral_integer_property

instance structure_map_proper : IsProper rational_structure_map := scheme_factorization_property

instance structure_map_smooth_curve : SmoothOfRelativeDimension 1 rational_structure_map := scheme_chart_principle

instance standard_chart_nonempty : Nonempty (standard_chart 0) := scheme_polynomial_criterion_1 0

noncomputable def function_field_coordinates : Fin 2 → base_scheme_1.functionField :=
  ![1, generic_rational_function]

noncomputable def affine_chart (b : Fin 2) : base_scheme_1.affineOpens :=
  ⟨standard_chart b, Proj.isAffineOpen_basicOpen _ _ (variable_mem_degree_one b) one_pos⟩

private lemma formal_series_relation_one (x : base_scheme_1) : formal_series_relation x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one_1 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def rational_proper_integral_scheme : ProperIntegralSchemeData ℚ where
  X := base_scheme_1
  toBase := rational_structure_map
  dim := 1
  algebra := function_field_rat_algebra
  algebraMap_eq := rfl
  M := 1
  coord := function_field_coordinates
  diagonal_generator_ne_zero_1 i := by
    have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := scheme_integrality
    fin_cases i
    · simp [function_field_coordinates]
    · simpa [function_field_coordinates] using ht
  exists_chart_for_parameter_fiber := affine_chart
  mem_chart_iff_exists_polynomial b x := by
    fin_cases b
    · refine (integrality_criterion x).1.trans ?_
      simp [Fin.forall_fin_two, function_field_coordinates, formal_series_relation_one]
    · have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := scheme_integrality
      refine (integrality_criterion x).2.trans ?_
      simp [Fin.forall_fin_two, function_field_coordinates, formal_series_relation_one, div_self ht]
  exists_chart_mem x := (scheme_geometric_criterion x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  chart_relation_iff b y := by
    let _ := function_field_rat_algebra
    have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := scheme_integrality
    fin_cases b
    · refine (integral_scheme_estimate y).1.trans ?_
      have : (Set.range fun i => function_field_coordinates i / function_field_coordinates 0) =
          insert 1 {generic_rational_function} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, function_field_coordinates, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one_1]
    · refine (integral_scheme_estimate y).2.trans ?_
      have : (Set.range fun i => function_field_coordinates i / function_field_coordinates 1) =
          insert 1 {generic_rational_function⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, function_field_coordinates, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one_1]

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

noncomputable abbrev base_field_element : rational_proper_integral_scheme.K :=
  rational_proper_integral_scheme.coord 1

noncomputable def rational_integral_polynomial : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def exists_cartier_divisor_data : TopologicalSpace.Closeds base_scheme_1 :=
  ⟨ProjectiveSpectrum.zeroLocus binary_polynomial_spaces {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def arithmetic_ideal_sheaf : base_scheme_1.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal exists_cartier_divisor_data

noncomputable def rational_binary_coordinate (b : Fin 2) : rational_proper_integral_scheme.K :=
  aeval (fun i => rational_proper_integral_scheme.coord i / rational_proper_integral_scheme.coord b)
    (rational_integral_polynomial.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def top_differential_form_2 :
    Fin 2 → ⋀[rational_proper_integral_scheme.K]^rational_proper_integral_scheme.dim
      Ω[rational_proper_integral_scheme.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (base_field_element * (base_field_element - 1))⁻¹ •
      KaehlerDifferential.D ℚ rational_proper_integral_scheme.K base_field_element,
    exteriorPower.ιMulti _ _ fun _ => (base_field_element - 1)⁻¹ •
      KaehlerDifferential.D ℚ rational_proper_integral_scheme.K base_field_element]

end

end w_arith.V.SchemeSetting_1
