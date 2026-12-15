import P.PeriodValueModel_M73029
import P.WittCoordinateLift_M77920

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Eff_100 AlgebraicGeometry Matrix Height Module

def witt_lift_compatibility {K : Equ_100} {A : Abe_100 K} (P : WittCoordinateLift A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).derivation_compatibility_of_realizations ⁻¹ᵁ O

def frame_degree_condition (g N d c : ℕ) : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ WittCoordinateLift A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : WittCoordinateLift A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → AbelianUniformizationCondition (U := U) t u → Adj_101 Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ eve_101 Ω a) = WittCoordinateLift.map A σ σ.comp_id P → witt_lift_compatibility P →
  ∃ (L : Equ_100) (_ : NumberField L) (o : PeriodValueModel g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.period_value_model_condition η) ∧ ∀ η, o.period_value_model_condition η → 1 + logHeight (o.y 0) ≤ c * η

def arithmetic_geometry_condition_10 : Prop := NumberFieldPolynomials_2.number_field_polynomial_relation_1 →
  ∀ g N d : ℕ, g ≠ 0 → 2 * matrix_dimension_bound_1 g ≤ N → 8 ∣ N → ∃ c, frame_degree_condition g N d c

end NumberFieldEmbeddings_1
