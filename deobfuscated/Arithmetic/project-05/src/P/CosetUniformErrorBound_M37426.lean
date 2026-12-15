module
public import P.PairedCoordinateIndex_M97412
public import P.ExplicitInequalities_M28577

@[expose] public section

namespace w_arith.V.SchemeSetting_1
def valuation_growth_bound_jump : ℕ → ℕ := EffectiveForm_1.jump_1 log_derivative_unit_det_criterion.valuation_growth_bound_1
def geometric_degree_bound_2 : ℕ → ℕ := EffectiveForm_1.jump_1 log_derivative_unit_det_criterion.valuation_growth_function
end w_arith.V.SchemeSetting_1

noncomputable section
namespace w_arith.V.SchemeSetting_1
open AlgebraicGeometry NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 ProperIntegralSchemeData

def differential_family_condition {k : Type} [Field k] [NumberField k] {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  height_index_condition g d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, Quo_100 g (V.exists_homogeneous_tensor_poly d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def uniform_error_bound_1 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData)
    (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ideal_sheaf_condition_2 D → (∀ i, V.differential_divisor_condition D a (ω i)) → a ≤ g → differential_family_condition g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), point_relation P V.coord y → point_relation P ω z → y 0 ≠ 0 →
        (Exceptional_1 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.ideal_sheaf_height D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def coset_uniform_error_bound : Prop := uniform_error_bound_1 (faltings_coset_bound G) fun g r L L₀ => L / r - L₀ + G (g + r)
def uniform_error_bound_linear_in_level : Prop := uniform_error_bound_1 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def arithmetic_geometry_condition_15 : Prop := number_field_extension_condition_11 → exists_integral_homogeneous_separator → regular_differential_of_divisor_condition →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → exceptional_generator_arithmetic_bounds G → intermediate_field_height_bound_4 G →
    (log_derivative_unit_det_criterion.coset_valuation_error_bound G → coset_uniform_error_bound G') ∧ (log_derivative_unit_det_criterion.linear_valuation_error_bound G → uniform_error_bound_linear_in_level G')
def arithmetic_geometry_condition_16 : Prop := arithmetic_extension_condition_1 → ∀ G, coset_uniform_error_bound G → arithmetic_scheme_condition

def arithmetic_geometry_condition_22 : Prop := (Computable valuation_growth_bound_jump ∧ coset_uniform_error_bound valuation_growth_bound_jump) ∧
  Computable geometric_degree_bound_2 ∧ uniform_error_bound_linear_in_level geometric_degree_bound_2

end w_arith.V.SchemeSetting_1
