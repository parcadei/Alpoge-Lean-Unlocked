module
public import P.LocalNumberFieldValuationCondition_M62110

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace w_arith.V.SchemeSetting_1 ProperIntegralVariety

abbrev to_proper_integral_variety {k : Type} [Field k] (V : ProperIntegralSchemeData k) : ProperIntegralVariety k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def divisor_ideal_condition {k : Type} [Field k] {V : ProperIntegralVariety k} (D' : V.CartierDivisor) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    is_unit_at x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def cartier_divisor_condition {k : Type} [Field k] (V : ProperIntegralSchemeData k) (A : (to_proper_integral_variety V).CartierDivisor) : Prop :=
  ∀ b, A.regular_on_affine (V.exists_chart_for_parameter_fiber b) (V.coord 0 / V.coord b)

def arithmetic_scheme_condition_9 : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D →
  ∃ D' : V.CartierDivisor, divisor_ideal_condition D' D ∧ D'.vojta_conjecture_for_places ∧ D'.log_has_finite_support_of_finite_ne_one = D.support

def number_field_scheme_condition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k),
  ∃ A, cartier_divisor_condition V A ∧ A.projective_measure_condition

def exists_variety_point_preserving_relations : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k) (F : Type) [Field F]
  [Algebra k F] (P : V.FieldValuedPoint F), ∃ P' : (to_proper_integral_variety V).FieldValuedPoint F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ is_unit_at (V := to_proper_integral_variety V) P.pt (f i)) →
      ProperIntegralSchemeData.point_relation P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.value_1 ∘ f)

def geometric_point_condition : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData)
  (K D' A : (to_proper_integral_variety V).CartierDivisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.is_admissible_volume_form ω →
  divisor_ideal_condition D' D → cartier_divisor_condition V A → V.differential_divisor_condition D a (f • ω) →
    ∀ x, formal_series_relation x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def number_field_model_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
  (D : V.X.IdealSheafData) (D' : (to_proper_integral_variety V).CartierDivisor) (l : (to_proper_integral_variety V).local_model), ideal_sheaf_condition_2 D →
  divisor_ideal_condition D' D → D'.divisor_place_condition l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (to_proper_integral_variety V).FieldValuedPoint F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.local_projective_condition D (c • fun i => P.value_1 (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.local_projective_condition D (c • fun i => P.value_1 (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (Place_1.bound (.inr w) N)

def has_arithmetic_model : Prop := vojta_condition_of_etale_local_equations → arithmetic_scheme_condition_9
def has_smooth_model : Prop := function_field_fraction_of_stalk → number_field_valuation_hypothesis_5 → adapted_derivation_basis → etale_valuation_condition_5 → number_field_scheme_condition_2
def has_rational_point : Prop := AbsoluteValueExtensionLaws → exists_stalk_unit_off_support → local_number_field_valuation_condition → number_field_scheme_condition_2 → uniform_matrix_estimate →
  etale_valuation_condition_2 → local_number_field_condition → number_field_model_condition
def arithmetic_scheme_condition_reduction : Prop := AbsoluteValueExtensionLaws → local_number_field_valuation_condition → finite_support_of_divisor_place_condition → etale_extension_condition → uniform_matrix_estimate → etale_valuation_condition_2 →
  local_number_field_condition → number_field_valuation_approximation → arithmetic_scheme_condition_9 → number_field_scheme_condition_2 → exists_variety_point_preserving_relations → geometric_point_condition →
    number_field_model_condition → finite_arithmetic_condition_2 → arithmetic_scheme_condition

end w_arith.MonotoneChainCompleteness
