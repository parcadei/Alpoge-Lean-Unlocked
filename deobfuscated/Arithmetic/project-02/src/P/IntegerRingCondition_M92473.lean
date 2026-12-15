import P.Core_M82499
import P.PrescribedLocalFactors_M64153
import P.Value_M64896

open ExplicitBounds_1 ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain NumberFieldEmbeddings_1 denominator_number_field_valuation_condition regular_derivation_fiberwise_tower_principle

def ArithmeticLattices.exponent_threshold (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * denominator_number_field_valuation_condition.field_size_bound b n (field_complexity_bound b n (recursive_integrality_bound e C b))

namespace AbelianSetting_1

open ArithmeticLattices (exponent_threshold)

def integer_ring_condition : Prop := CMFieldProperties_1 ∧ ∀ e C, (NumberFieldPolynomials_2.degree_coefficient_bounds e C → polynomial_jet_compatibility (triple_growth_bound e C) ∧
  Torsion_1 (torsionBound_1 e C) ∧ Count_1 (exponent_threshold e C) ∧ is_valid_search_procedure (fun T => explicit_constant_candidates T e C) Exists ∧
    is_valid_search_procedure (fun T δ => bounded_integral_forms T δ e C) ExistsUnique) ∧ (is_valid_search_procedure (fun T => explicit_constant_candidates T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (triple_growth_bound e C) ∧ Computable₂ (torsionBound_1 e C) ∧
        Computable₂ (exponent_threshold e C))

end AbelianSetting_1
