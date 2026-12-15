import P.PolynomialSizeParameters_M97649
import P.BinaryNatFunctionCondition_M02387
import P.AnalyticDomainData_M95459
import P.ExistsHomogeneousExtension_M44798
import P.CombinedPolynomialBoundDominates_M21353
import P.ExistsHomogeneousExtension_M82765

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open D E

def polynomial_degree_bound_14 : ℕ → ℕ → ℕ → ℕ := Curves_1.perfect_field_bound_transform Curves_1.arithmetic_degree_bound
def polynomial_height_bound (a N d : ℕ) : ℕ := ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (Curves_1.polynomial_size_bound_by_degree
    a N d)

end ExplicitBounds_1.ArithmeticCoordinates

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open E Ari_102 Ari_102.Pri_101.PolynomialElimination_2

section Field
open NumberField Polynomial D
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def ternary_bound_condition_1 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * Curves_1.local_polynomial_height G α β lam < AbcStatement_1.ht t → (J₀ : ℝ) ≤
        AbcStatement_1.ht t →
    ∃ (J : ℝ) (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_loc_20110 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_loc_20110 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_loc_20110 * Curves_1.weight_vector a l * J ∧ h_loc_20110 *
          Curves_1.weight_vector a l ≤ 1 / 5) ∧
      (∀ i, (Curves_1.auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ Curves_1.polynomial_size_bound_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((Curves_1.auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (Curves_1.auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * Curves_1.bidegree_bound a N * h_loc_20110 : ℝ) + 1 / Curves_1.polynomial_size_bound_by_degree a N d ≤
          (Curves_1.bidegree_bound a N + 1 : ℕ) * (derivation_finset_prod (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ derivation_finset_prod M ≤ Curves_1.polynomial_size_bound_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ M →
          Curves_1.polynomial_size_bound_by_degree a N d < p →
        ∃ (α' β' : padic_matrix_set_transform p) (h_loc_24045 : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)), Curves_1.WeightedHomogeneousMonic a N (rational_matrix_algebra_extension_condition.map
            (MvPolynomial.map σ)) ∧
          Curves_1.PointedSingularEtaleChart a N ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves_1.witt_constant_coeff)) α' β' h_loc_24045 ∧
          MvPolynomial.eval ![0, 1] (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves_1.witt_constant_coeff))
            (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map
                Curves_1.witt_constant_coeff)))) ≠ 0 ∧
          MvPolynomial.eval ![Curves_1.witt_constant_coeff (σ (z 0)), Curves_1.witt_constant_coeff (σ (z 2))]
            (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map Curves_1.witt_constant_coeff))
              (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  Curves_1.witt_constant_coeff)))) ≠ 0 ∧
          Curves_1.witt_constant_coeff (σ (z 0)) ≠ 0 ∧ Curves_1.witt_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (Curves_1.auxiliary_polynomial_pair (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section RankLevelSizeBounds
def finite_log_bound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → polynomial_height_bound a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ polynomial_lifting_property.polynomial_degree_bound_12 (polynomial_height_bound a N d) ∧
      2 * polynomial_lifting_property.polynomial_degree_bound_12 (polynomial_height_bound a N d) + 2 ≤ (15 * a * N * d) ^ 288
def number_field_condition_32 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → polynomial_degree_bound_14 a N d ≤
    (15 * a * N * d) ^ 40
end RankLevelSizeBounds

end ExplicitBounds_1.ArithmeticCoordinates
