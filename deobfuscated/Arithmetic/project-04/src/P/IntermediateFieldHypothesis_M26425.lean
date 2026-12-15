module
public import P.ExistsCartierDivisorData_M44123
public import P.ArithmeticSchemeCondition_M82565
public import P.SharpInequalityAt_M24050

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module ProperIntegralSchemeData

section

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

def abc_field_inequality_of_scheme_condition : Prop := arithmetic_scheme_condition → AbcStatement_1.abc_field_inequality

def intermediate_field_hypothesis_4 : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(base_scheme_1, standard_chart b) ≃+* Polynomial ℚ,
    ∀ (x : base_scheme_1) (hx : x ∈ standard_chart b),
      algebraMap _ base_scheme_1.functionField
          (base_scheme_1.presheaf.germ (standard_chart b) x hx (e.symm Polynomial.X)) =
        function_field_coordinates (b + 1) / function_field_coordinates b

def intermediate_number_field_extension_condition : Prop :=
  ∀ y : base_scheme_1, IsRegularLocalRing (base_scheme_1.presheaf.stalk y)

def number_field_adjoin_condition : Prop := intermediate_field_hypothesis_4 → intermediate_number_field_extension_condition

def intermediate_number_field_extension_hypothesis : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(base_scheme_1, standard_chart b),
    (affine_chart b).2.fromSpec ⁻¹' (exists_cartier_divisor_data : Set base_scheme_1) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : base_scheme_1) (hx : x ∈ standard_chart b),
        algebraMap _ base_scheme_1.functionField
            (base_scheme_1.presheaf.germ (standard_chart b) x hx h) =
          rational_binary_coordinate b

def tower_intermediate_field_condition : Prop := intermediate_field_hypothesis_4 → intermediate_number_field_extension_hypothesis

def standard_chart_coordinate_section : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(base_scheme_1, standard_chart b),
    arithmetic_ideal_sheaf.ideal (affine_chart b) = Ideal.span {h} ∧
      ∀ (x : base_scheme_1) (hx : x ∈ standard_chart b),
        algebraMap _ base_scheme_1.functionField
            (base_scheme_1.presheaf.germ (standard_chart b) x hx h) =
          rational_binary_coordinate b

def intermediate_field_extension_condition : Prop := intermediate_number_field_extension_hypothesis → standard_chart_coordinate_section

def intermediate_number_field_embedding_condition : Prop :=
  ∀ y : base_scheme_1, ∃ (U : base_scheme_1.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(base_scheme_1, U.1)) (J : Finset (Fin n)),
    local_coordinate_condition (base_scheme_1.presheaf.stalk y) n
        (fun i => base_scheme_1.presheaf.germ U.1 y hy (f i)) ∧
      arithmetic_ideal_sheaf.ideal U = Ideal.span {∏ i ∈ J, f i}

def intermediate_arithmetic_specialization_condition : Prop :=
  intermediate_field_hypothesis_4 → standard_chart_coordinate_section → intermediate_number_field_embedding_condition

def tower_intermediate_field_embedding_condition : Prop :=
  standard_chart_coordinate_section →
    ∀ i, rational_proper_integral_scheme.differential_divisor_condition arithmetic_ideal_sheaf 0 (top_differential_form_2 i)

def tower_intermediate_number_field_condition : Prop :=
  rational_proper_integral_scheme.mem_witt_ideal_saturation arithmetic_ideal_sheaf rational_integral_polynomial

def tower_intermediate_field_degree_condition : Prop :=
  standard_chart_coordinate_section → tower_intermediate_number_field_condition

def intermediate_number_field_degree_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    rational_proper_integral_scheme.ideal_sheaf_height arithmetic_ideal_sheaf ![1, x] ≤ AbcStatement_1.logarithmicRadical_1 x

def intermediate_field_tower_condition : Prop := tower_intermediate_number_field_condition → intermediate_number_field_degree_condition

def intermediate_number_field_tower_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : rational_proper_integral_scheme.FieldValuedPoint (IntermediateField.adjoin ℚ {x}))
      (s : rational_proper_integral_scheme.X.presheaf.stalk P.pt),
      algebraMap _ rational_proper_integral_scheme.K s = base_field_element ∧
        P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def tower_intermediate_field_descent_condition : Prop := intermediate_field_hypothesis_4 → intermediate_number_field_tower_condition

def point_relations_of_stalk_value : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : rational_proper_integral_scheme.FieldValuedPoint F)
    (s : rational_proper_integral_scheme.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ rational_proper_integral_scheme.K s = base_field_element →
    P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s) = x →
    point_relation P rational_proper_integral_scheme.coord ![1, x] ∧ point_relation P top_differential_form_2 ![1, x]

def tower_intermediate_field_height_condition : Prop :=
  standard_chart_coordinate_section →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : rational_proper_integral_scheme.FieldValuedPoint F)
      (s : rational_proper_integral_scheme.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ rational_proper_integral_scheme.K s = base_field_element →
      P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ arithmetic_ideal_sheaf.support

def intermediate_number_field_descent_condition : Prop :=
  ∀ Z : TopologicalSpace.Closeds rational_proper_integral_scheme.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : rational_proper_integral_scheme.FieldValuedPoint F)
        (s : rational_proper_integral_scheme.X.presheaf.stalk P.pt),
        algebraMap _ rational_proper_integral_scheme.K s = base_field_element → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s)) f = 0

def intermediate_number_field_adjoin_condition : Prop := intermediate_field_hypothesis_4 → intermediate_number_field_descent_condition

def intermediate_field_hypothesis_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def radical_add_log_discr_mono : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      AbcStatement_1.logarithmicRadical_1 (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end w_arith.V.SchemeSetting_1
