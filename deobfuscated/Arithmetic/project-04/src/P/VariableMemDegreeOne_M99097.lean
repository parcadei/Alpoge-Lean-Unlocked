module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial ProperIntegralSchemeData

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev binary_polynomial_spaces : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev base_scheme_1 : Scheme := Proj binary_polynomial_spaces

theorem variable_mem_degree_one (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ binary_polynomial_spaces 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev standard_chart (i : Fin 2) : base_scheme_1.Opens :=
  Proj.basicOpen binary_polynomial_spaces (X i)

noncomputable def rational_structure_map : base_scheme_1 ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero binary_polynomial_spaces ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (binary_polynomial_spaces 0)))

@[instance_reducible]
noncomputable def function_field_rat_algebra [IsIntegral base_scheme_1] :
    Algebra ℚ base_scheme_1.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ rational_structure_map.appTop ≫
    base_scheme_1.presheaf.germ ⊤ (genericPoint base_scheme_1) trivial).hom

noncomputable def generic_rational_function [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] :
    base_scheme_1.functionField :=
  base_scheme_1.germToFunctionField (standard_chart 0)
    ((Proj.basicOpenIsoAway binary_polynomial_spaces (X 0) (variable_mem_degree_one 0) one_pos).hom
      (HomogeneousLocalization.Away.mk binary_polynomial_spaces (variable_mem_degree_one 0) 1 (X 1) (by
        simpa using variable_mem_degree_one 1)))

def scheme_condition_8 : Prop := IsIntegral base_scheme_1

def structure_morphism_is_proper : Prop := IsProper rational_structure_map

def structure_morphism_smooth_relative_dim_one : Prop := SmoothOfRelativeDimension 1 rational_structure_map

def scheme_morphism_condition_1 : Prop := ∀ i, Nonempty (standard_chart i)

def scheme_morphism_condition_2 : Prop := ∀ x : base_scheme_1, x ∈ standard_chart 0 ∨ x ∈ standard_chart 1

def scheme_condition : Prop :=
  ∀ [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)], generic_rational_function ≠ 0

def scheme_chart_condition_2 : Prop :=
  ∀ [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] (x : base_scheme_1),
    (x ∈ standard_chart 0 ↔ formal_series_relation x generic_rational_function) ∧
      (x ∈ standard_chart 1 ↔ formal_series_relation x generic_rational_function⁻¹)

def scheme_point_condition : Prop :=
  ∀ [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)] (y : base_scheme_1.functionField),
    ((∀ x ∈ standard_chart 0, formal_series_relation x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_rat_algebra {generic_rational_function}) ∧
    ((∀ x ∈ standard_chart 1, formal_series_relation x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ function_field_rat_algebra {generic_rational_function⁻¹})

def generic_kaehler_differential_ne_zero : Prop :=
  ∀ [IsIntegral base_scheme_1] [Nonempty (standard_chart 0)],
    @KaehlerDifferential.D ℚ base_scheme_1.functionField _ _ function_field_rat_algebra generic_rational_function ≠ 0

def scheme_lifting_condition : Prop :=
  ∃ (pt : base_scheme_1) (iso : base_scheme_1.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((base_scheme_1.residue pt).hom (base_scheme_1.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ rational_structure_map.appTop).hom c))) = c

def scheme_condition_2 : Prop :=
  scheme_condition_8 → structure_morphism_is_proper → structure_morphism_smooth_relative_dim_one → scheme_morphism_condition_1 → scheme_morphism_condition_2 →
    scheme_condition → scheme_chart_condition_2 → scheme_point_condition → generic_kaehler_differential_ne_zero →
    scheme_lifting_condition → number_field_conjugacy_condition

end w_arith.V.SchemeSetting_1
