import P.NormKroneckerEqMul_M18682

set_option autoImplicit false

namespace differentiable_function_integral_estimate
open is_admissible_matrix

def arithmetic_index_condition (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, Ari_100 k g M → P M
def matrix_bound_induction_step (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), dist_le_of_observable_family_close g r M 𝔲 → Prop) : Prop :=
  ∀ g, arithmetic_index_condition k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem arithmetic_index_condition.eve_100 (h : arithmetic_index_condition k g P) (h' : arithmetic_index_condition k g Q) : arithmetic_index_condition k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem arithmetic_index_condition.mono (h : arithmetic_index_condition k g P) (h' : ∀ M, 0 < M → P M → Q M) : arithmetic_index_condition k g Q := fun M l => h' M l.1 (h M l)
theorem arithmetic_index_condition.up (h : arithmetic_index_condition k g P) : arithmetic_index_condition (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem arithmetic_index_condition.exists_auxiliary_constant (h : arithmetic_index_condition k (g + g) P) : arithmetic_index_condition (k + 1) g P := fun M l => h M l.exists_auxiliary_constant

end differentiable_function_integral_estimate

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def arithmetic_level_condition (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∃ c 𝒯, Num_100 g M c 𝒯

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def exists_analytic_bounds_of_symmetric_subspace (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (dist_le_of_observable_family_close g r M 𝔲)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def indexed_infinite_place_condition (infinite_place_bounds_1 : ℕ) : Prop := matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 D => F.Spec (theta_coordinate_value_pow_four_transform g r) D.θ D.is_subalgebra_orbit_image D.map_aeval_eq_zero_of_ker_le D.BoundedCoefficientFamily (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, SmallRangeSequence 𝔥 T → bounded_doubled_coordinates g 𝔲 ≤ 𝔥 →
    F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔥 T)) + Module.finrank ℚ 𝔲 = dyadic_quadratic_valuation_bound 𝔥 T

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def infinite_place_bound_condition_1 (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (𝔮 𝔟 h_arg_4013 : Lie (g + r)) admissible_subobject (a a' : WittCoordinateLift (g + r)), LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject → SmallRangeSequence 𝔮 a →
  a' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 a → SmallRangeSequence h_arg_4013 a' →
    (∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) (D₁ : dist_le_of_observable_family_close g r M admissible_subobject), bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → coordinate_field_relation_1 F.Alg_100 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.Alg_100) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ γ' ∈ iterated_ratio_analytic_criterion g r M, SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 p) ∧ SmallRangeSequence h_arg_4013 (arithmeticAction_1 γ'.1 p') ∧ arithmeticAction_1 γ'.1 p' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 γ.1 p)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def number_field_place_bound (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (T : ℂ → WittCoordinateLift (g + r)) (c₀ : is_admissible_complex_matrix g r M), witt_curve_condition_1 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, lie_subspace_compatible 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) ∧
    ∀ a b, complex_family_growth a (exists_uniform_residue_bound T) → complex_family_growth b (fun t => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T t)) → dyadic_quadratic_valuation_bound 𝔩 (T 0) + 1 ≤ a + b

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def commutator_as_sum_of_conjugation_differences (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (W : Set (WittCoordinateLift (g + r))), F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) (F.exists_valuation_comparison_family (co M)) W →
  ∃ (B : Set (WittCoordinateLift (g + r))) (h : WittCoordinateLift (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.exists_valuation_comparison_family (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) B) ∧
    (∀ T ∈ B, lie_subspace_compatible 𝔩 T ∧ B ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ ∀ h_arg_6425, B ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T → 𝔩 ≤ h_arg_6425) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound (g + r)),
      (∀ i, γ i ∈ iterated_ratio_analytic_criterion g r M ∧ ∀ T ∈ B, arithmeticAction_1 (γ i).1 T ∈ B) ∧ ∀ Y, rational_block_condition Y →
        A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def theta_locus_of_section_curve_growth (infinite_place_bounds_1 : ℕ) : Prop := matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 D => ∀ V (Z : FilteredRationalSection g r M 𝔲) (T : ℂ → WittCoordinateLift (g + r)), F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V →
  witt_curve_condition_1 T → T 0 ∈ Z.Pol_101 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, lie_subspace_compatible 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) →
    complex_family_growth (1 + dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 (T 0)) (T 0)) (exists_uniform_residue_bound T)) → D.theta_locus_at V (T 0)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def archimedean_degree_condition (infinite_place_bounds_1 : ℕ) : Prop := matrix_bound_induction_step infinite_place_bounds_1 fun g r _ _ D => ∀ V, F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → ∀ p ∈ theta_coordinate_value_pow_four_transform g r,
  (∀ p' ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ p) (D.θ p') → D.map_aeval_eq_zero_of_ker_le p' = D.map_aeval_eq_zero_of_ker_le p ∧ (D.theta_locus_at V p' → D.theta_locus_at V p)) ∧
  ∀ γ, laurent_series_compatible γ → F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (arithmeticAction_1 γ.1 '' V) ∧ D.map_aeval_eq_zero_of_ker_le (arithmeticAction_1 γ.1 p) = arithmeticAction_1 γ.1 '' D.map_aeval_eq_zero_of_ker_le p ∧
    (D.theta_locus_at (arithmeticAction_1 γ.1 '' V) (arithmeticAction_1 γ.1 p) → D.theta_locus_at V p)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def theta_locus_of_escaping_curve (infinite_place_bounds_1 : ℕ) : Prop := matrix_bound_induction_step infinite_place_bounds_1 fun g r _ 𝔲 D => ∀ V (T : ℂ → WittCoordinateLift (g + r)), F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family V → witt_curve_condition_1 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → complex_family_growth 1 (exists_uniform_residue_bound T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (T 0)) → D.theta_locus_at V (T 0)

end is_admissible_matrix
end
end

section
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex SiegelGeometry NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def matrix_induction_weight_balance (infinite_place_bounds_1 : ℕ) : Prop := matrix_bound_induction_step infinite_place_bounds_1 fun g r M 𝔲 D => (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (k : Equ_100) (e : is_admissible_complex_matrix g r M → ℤ), dou_100 M ∈ k →
    (∀ i, definable_coordinate_bounds (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (map_mod_principal S) = 0) →
      ∏ j, is_admissible_matrix.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ theta_coordinate_value_pow_four_transform g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (map_mod_principal S) = 0

end is_admissible_matrix.galois_equivariant_correspondence_growth
end
end

