import P.PolynomialSizeParameters_M97649
import P.BinaryNatFunctionCondition_M60174
import P.ConstantH_M44363
import P.IntegralPolynomialTests_M18430
import P.CompatibleLevelOperators_M49103
import P.PowLeExpOfFourMulSqLe_M73564
import P.IsAdicCompleteSpanGenerator_M24403
import P.ExistsIntegralLiftOfInteger_M71588
import P.PrimitiveElementConstant_M44652
import P.AnalyticDomainData_M95459
import P.AbcHeightNonneg_M10147
import P.ExistsSubsetShiftOfNormLe_M66270
import P.ArithmeticDegreeBoundSpec_M91550
import P.HouseZero_M17239
import P.WeightedLogarithmicDegreeBound_M12005
import P.BaseChangeOfCompatibleMaps_M10989
import P.MapBinarySpecialization_M22706

namespace w_arith.polynomial_jet_compatibility
open D E

def finite_type_polynomial_complexity_bound (r n M : ℕ) : ℕ := ConstantTuple_1.quadratic_update_recursive_bound n (r * M)
def polynomial_complexity_bound_35 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def polynomial_size_bound (b n k : ℕ) : ℕ := 2 * k * ConstantFamily_1.comparisonConstant_1 b n (20 * k ^ 4)
def degree_growth_bound_1 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def growth_index_1 (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def polynomial_data_size_bound (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def polynomial_degree_bound_14 : ℕ → ℕ → ℕ → ℕ :=
  combined_polynomial_bound_1 (combine_ternary_degree_bounds (derived_degree_bound polynomial_data_size_bound) arithmetic_degree_bound)
    (combined_degree_bound_3 (recursive_degree_estimate_1 polynomial_data_size_bound) logarithmic_degree_bound_parameter) (ternary_function_degree_bound polynomial_data_size_bound)
def polynomial_height_bound (a N d : ℕ) : ℕ := blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d)
def complex_curve_height (a N d : ℕ) : ℕ := growth_index_1 (24 * d + 28) (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d))
def polynomial_degree_bound_69 (a N d : ℕ) : ℕ := polynomial_size_bound (24 * d + 28) 2 (complex_curve_height a N d)
def finite_count_bound_2 (a N d : ℕ) : ℕ := (degree_growth_bound_1 (polynomial_degree_bound_69 a N d) + 1) * complex_curve_height a N d
def finsum_over_fiber_eq_base_add_ite (a N d : ℕ) : ℕ := polynomial_degree_bound_14 a N d * ((finite_count_bound_2 a N d + 1 + 1) * polynomial_height_bound a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (RationalUltrascale.exponential_growth_index_2 2 (polynomial_degree_bound_69 a N d)) (finite_count_bound_2 a N d))
  ((10 ^ 4 * polynomial_height_bound a N d ^ 8 * (finite_count_bound_2 a N d + 1)) ^ 2)

end w_arith.polynomial_jet_compatibility

noncomputable section
namespace w_arith.polynomial_jet_compatibility
open E Ari_102 Ari_102.Pri_101.PolynomialElimination_2

section Calculus
open MvPolynomial ConstantTuple_1

def polynomial_vanishing_hypothesis : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], finite_type_polynomial_complexity_bound r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Pol_101 K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ weight_filtration_1 p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ finite_type_polynomial_complexity_bound r n M) → Q ∈ weight_filtration_submodule _ K (integer_witt_lift p K ω) 1 θ) → Q = 0

def polynomial_height_condition_70 : Prop := polynomial_vanishing_hypothesis → MultivariatePolynomialCoefficients.bounded_period_expansion finite_type_polynomial_complexity_bound

def coefficient_size_condition : Prop := ∀ (T : FiniteVariableData) (b : ℕ), T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  finite_variable_packing_condition T (RationalUltrascale.exponential_growth_index_2 T.n (polynomial_size_bound b T.n T.k)) (degree_growth_bound_1 (polynomial_size_bound b T.n T.k))

structure AuxiliarySizeBounds (r b n s k R : ℕ) : Prop where
  exi_138 : 100 * k ^ 3 + 24 ≤ R
  count : degree_weight_3 k s s / R < (period_point_functional k s / 2) ^ b
  theta : 3 ≤ period_point_functional k s * R
  eq_zero_of_grid_vanishing : finite_type_polynomial_complexity_bound r n (polynomial_size_bound_5 k s) < R
  log : (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp r n k s + 2) * (k + 1)) + 2 ≤ assemble_modular_levels k / k * R
  differential_membership_iff : (k + 2) ^ s * ((1 + (finite_type_polynomial_complexity_bound r n (polynomial_size_bound_5 k s) + 1) ^ r) + 4) ≤ R

def arithmetic_degree_condition_21 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    polynomial_complexity_bound_35 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → AuxiliarySizeBounds (Fintype.card ι) b n s k R →
    (∀ T : FiniteVariableData, T.AdmissibleHeightParameters → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → finite_variable_packing_condition T J₀ Q) →
    finite_atlas_condition ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def polynomial_degree_bound_52 : Prop := MultivariatePolynomialCoefficients.bounded_period_expansion finite_type_polynomial_complexity_bound → arithmetic_degree_condition_21

def polynomial_degree_condition_32 : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → AuxiliarySizeBounds r b 2 1 k (growth_index_1 b k)

def number_field_polynomial_condition_107 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    finite_atlas_condition (finsupp_integer_weight_compatibility.augmented_variable_index ι φ s) (finsupp_integer_weight_compatibility.base_or_paired_fiber_index κ φ s) φ n s (finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad k) J₀ Q →
    DifferentialHypotheses ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def arithmetic_height_condition_13 : Prop := ∀ a N d : ℕ,
  uniform_parameter_bounds d (Fin 5) (Fin 2) 2 1 (D.self_pairing_eq_one_of_not_isomorphic a N d) (shift a N d) ((finite_count_bound_2 a N d + 1 + 1) * polynomial_height_bound a N d)

def polynomial_evaluation_bound_5 : Prop := coefficient_size_condition → arithmetic_degree_condition_21 → polynomial_degree_condition_32 → number_field_polynomial_condition_107 → block_size_condition blockSize_1 → arithmetic_height_condition_13
end Calculus

section Field
open NumberField Polynomial D
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def ternary_bound_condition_1 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * specialization_height G α β lam < AbcStatement_1.ht t → (J₀ : ℝ) ≤ AbcStatement_1.ht t →
    ∃ (J : ℝ) (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_loc_20110 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_loc_20110 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_loc_20110 * wt a l * J ∧ h_loc_20110 * wt a l ≤ 1 / 5) ∧
      (∀ i, (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ self_pairing_eq_one_of_not_isomorphic a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (lie_representation_of_adjoint_generation rational_matrix_algebra_extension_condition m0 i) = 0) ∧
      derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * degree_sum_le_cubic_bound a N * h_loc_20110 : ℝ) + 1 / self_pairing_eq_one_of_not_isomorphic a N d ≤ (degree_sum_le_cubic_bound a N + 1 : ℕ) * (derivation_finset_prod (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ derivation_finset_prod M ≤ self_pairing_eq_one_of_not_isomorphic a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ M → self_pairing_eq_one_of_not_isomorphic a N d < p →
        ∃ (α' β' : padic_matrix_set_transform p) (h_loc_24045 : OrthogonalTripotentDecomposition (padic_matrix_set_transform p)), WeightedMonicPolynomial a N (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) ∧
          SingularChartParameters a N ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)) α' β' h_loc_24045 ∧
          MvPolynomial.eval ![0, 1] (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1))
            (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 ∧
          MvPolynomial.eval ![witt_constant_coeff_1 (σ (z 0)), witt_constant_coeff_1 (σ (z 2))]
            (exists_residue_specialization ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1))
              (derivative ((rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 ∧
          witt_constant_coeff_1 (σ (z 0)) ≠ 0 ∧ witt_constant_coeff_1 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (lie_representation_of_adjoint_generation (rational_matrix_algebra_extension_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0

def number_field_polynomial_condition_45 : Prop := ternary_growth_condition polynomial_data_size_bound → perfect_field_bound_condition arithmetic_degree_bound → ternary_bound_condition_1 polynomial_degree_bound_14

def polynomial_specialization_condition_68 : Prop := ternary_bound_condition_1 polynomial_degree_bound_14 → witt_polynomial_nonvanishing_condition → analytic_domain_condition_1 → arithmetic_height_condition_13 →
  ∀ a N d, polynomial_size_parameters a N d (finsum_over_fiber_eq_base_add_ite a N d) (shift a N d)
end Field

section RankLevelSizeBounds
def finite_log_bound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → polynomial_height_bound a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d) ∧ 2 * finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad (polynomial_height_bound a N d) + 2 ≤ (15 * a * N * d) ^ 288
def polynomial_height_condition_4 : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → polynomial_size_bound b 2 R ≤ R ^ (602 * b ^ 2)
def polynomial_complexity_condition_7 : Prop := 200 * modular_index_bound 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def number_field_condition_32 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → polynomial_degree_bound_14 a N d ≤ (15 * a * N * d) ^ 40
def arithmetic_coefficient_condition_6 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  finsum_over_fiber_eq_base_add_ite a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def polynomial_coefficient_bound_6 : Prop := finite_log_bound → polynomial_height_condition_4 → polynomial_complexity_condition_7 → number_field_condition_32 → arithmetic_coefficient_condition_6
end RankLevelSizeBounds

def polynomial_relation_bound_9 : Prop :=
  (∀ a N d, polynomial_size_parameters a N d (finsum_over_fiber_eq_base_add_ite a N d) (shift a N d)) → arithmetic_coefficient_condition_6 → explicit_polynomial_size_parameters
def polynomial_extension_condition_30 : Prop := D.binary_nat_function_condition_1 (fun _ m => m + 2) → explicit_polynomial_size_parameters → arithmetic_polynomial_bound_5
def polynomial_uniformity_condition_1 : Prop := D.scaled_observable_family_condition (fun N => 100 * (N + 1) ^ 6) → explicit_polynomial_size_parameters → arithmetic_matrix_bound_4

end w_arith.polynomial_jet_compatibility
