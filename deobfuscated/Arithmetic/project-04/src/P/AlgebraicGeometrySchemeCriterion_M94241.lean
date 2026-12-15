module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial ProperIntegralSchemeData

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def normalized_coordinate_value [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] :
    Fin 2 → base_scheme_1.functionField :=
  ![1, generic_rational_function]

private lemma formal_series_relation_one [IsIntegral base_scheme_1] (x : base_scheme_1) :
    formal_series_relation x 1 :=
  ⟨1, map_one _⟩

private lemma adjoin_insert_one_1 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def proper_integral_model [IsIntegral base_scheme_1] [IsProper rational_structure_map]
    [SmoothOfRelativeDimension 1 rational_structure_map] [Nonempty (standard_chart 0)]
    (eva_108 : scheme_condition) (hcov : scheme_morphism_condition_2) (hmem : scheme_chart_condition_2)
    (hreg : scheme_point_condition) : ProperIntegralSchemeData ℚ where
  X := base_scheme_1
  toBase := rational_structure_map
  dim := 1
  algebra := function_field_rat_algebra
  algebraMap_eq := rfl
  M := 1
  coord := normalized_coordinate_value
  diagonal_generator_ne_zero_1 i := by
    fin_cases i
    · simp [normalized_coordinate_value]
    · simpa [normalized_coordinate_value] using eva_108
  exists_chart_for_parameter_fiber i := ⟨standard_chart i, Proj.isAffineOpen_basicOpen _ _ (variable_mem_degree_one i) one_pos⟩
  mem_chart_iff_exists_polynomial b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, normalized_coordinate_value, formal_series_relation_one]
    · have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := eva_108
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, normalized_coordinate_value, formal_series_relation_one, div_self ht]
  exists_chart_mem x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  chart_relation_iff b y := by
    let _ := function_field_rat_algebra
    have ht : (generic_rational_function : base_scheme_1.functionField) ≠ 0 := eva_108
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => normalized_coordinate_value i / normalized_coordinate_value 0) = insert 1 {generic_rational_function} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, normalized_coordinate_value, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoin_insert_one_1]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => normalized_coordinate_value i / normalized_coordinate_value 1) = insert 1 {generic_rational_function⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, normalized_coordinate_value, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoin_insert_one_1]

private lemma exterior_derivative_inv {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

variable [IsIntegral base_scheme_1] [IsProper rational_structure_map] [SmoothOfRelativeDimension 1 rational_structure_map]
  [Nonempty (standard_chart 0)] (eva_108 : scheme_condition) (hcov : scheme_morphism_condition_2)
  (hmem : scheme_chart_condition_2) (hreg : scheme_point_condition)

private lemma coord_zero_eq_one : (proper_integral_model eva_108 hcov hmem hreg).coord 0 = 1 := rfl

private lemma differential_form_coord_one :
    (proper_integral_model eva_108 hcov hmem hreg).coord 1 = generic_rational_function := rfl

private noncomputable def top_differential_form :
    ⋀[(proper_integral_model eva_108 hcov hmem hreg).K]^(proper_integral_model eva_108 hcov hmem hreg).dim
      Ω[(proper_integral_model eva_108 hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (proper_integral_model eva_108 hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (proper_integral_model eva_108 hcov hmem hreg).K generic_rational_function

private lemma differential_form_ne_zero (hdiff : generic_kaehler_differential_ne_zero) :
    top_differential_form eva_108 hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (proper_integral_model eva_108 hcov hmem hreg).K
    Ω[(proper_integral_model eva_108 hcov hmem hreg).K⁄ℚ]) h
  dsimp only [top_differential_form] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma differential_form_property :
    (proper_integral_model eva_108 hcov hmem hreg).differential_divisor_condition ⊤ 2 (top_differential_form eva_108 hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : formal_series_relation (X := (proper_integral_model eva_108 hcov hmem hreg).X) x generic_rational_function :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (proper_integral_model eva_108 hcov hmem hreg).exists_chart_for_parameter_fiber 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_eq_one, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : formal_series_relation (X := (proper_integral_model eva_108 hcov hmem hreg).X) x generic_rational_function⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (proper_integral_model eva_108 hcov hmem hreg).exists_chart_for_parameter_fiber 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [coord_zero_eq_one, differential_form_coord_one, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact exterior_derivative_inv (k := ℚ) (K := (proper_integral_model eva_108 hcov hmem hreg).K) generic_rational_function

end

theorem algebraic_geometry_scheme_criterion : scheme_condition_2 := by
  intro h_arg_13797 h_loc_758 hsmooth hnon hcov eva_108 hmem hreg hdiff exists_ad_nilpotent_eigenvector_of_row_pairings
  have : IsIntegral base_scheme_1 := h_arg_13797
  have : IsProper rational_structure_map := h_loc_758
  have : SmoothOfRelativeDimension 1 rational_structure_map := hsmooth
  have : Nonempty (standard_chart 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
  exact ⟨proper_integral_model eva_108 hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, top_differential_form eva_108 hcov hmem hreg,
    differential_form_ne_zero eva_108 hcov hmem hreg hdiff, differential_form_property eva_108 hcov hmem hreg⟩

end w_arith.V.SchemeSetting_1
