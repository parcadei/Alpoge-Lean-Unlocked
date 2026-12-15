module
public import P.FieldValuedPoint_M66442

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module

def arithmetic_scheme_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.differential_divisor_condition D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.FieldValuedPoint F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), ProperIntegralSchemeData.point_relation P V.coord y →
    ProperIntegralSchemeData.point_relation P ω z →
    Height.logHeight z / finrank k F ≤ V.ideal_sheaf_height D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def arithmetic_geometry_condition_7 : Prop := AbcStatement_1.chart_fiber_height_condition → arithmetic_scheme_condition

end w_arith.V.SchemeSetting_1
