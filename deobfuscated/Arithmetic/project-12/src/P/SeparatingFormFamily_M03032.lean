import P.Bounded_M53959
import P.GradedOperatorExpansion_M88889

noncomputable section
namespace w_arith.LevelSeven_1.ExplicitInequalities_1
open w_arith.PolyValuations w_arith.BaseValGeom

def valuation_growth_condition_5 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, system_label_condition s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendsto_inner_completion_zero s ^ (2 * scale_dominates_zero ((e 3 + 3) ^ 3))
def polynomial_growth_condition_3 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → system_label_condition (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * scale_dominates_zero ((e 3 + 3) ^ 3) + 1)

def valuation_polynomial_condition_22 : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), system_label_condition u →
  ¬ ValueGroupArithmetic.field_tower_principle_1 fun i => (u i : R)
def SeparatingFormFamily : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → RegularDerivation D → (∀ i, u i ≠ 0) → u 0 = 1 →
  four_integer_conditions K u (fun _ e => 8 ∣ e) → Place_1 K v → (∃ t, sum_109 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ prime_matrix_condition_of_siegel_geometry K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ poi_100 K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def polynomial_reduction_condition_34 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → CyclicInvariantDivisor Ψ a b d L x y → Squarefree p → p.natDegree = 3 → polynomial_point_condition p t z →
  ¬ BoundedFiltration (polynomial_expression_bound_map_of_monomials c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def valuation_root_condition : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  field_coordinate_relations n Ψ c f → CyclicInvariantDivisor Ψ a b d L x y → subgroup_growth_condition Ψ c f x y

def polynomial_valuation_condition_5 : Prop := padic_approximate_log_existence → ProjectiveImageCriterion → valuation_hypothesis_1 → invariant_pair_prime_valuation_condition → prime_valuation_bound_1 → valuation_comparison_of_regular_derivation → height_bound_conjecture_1 → valuation_exponent_sum_dvd_eight_or_all_zero → SeparatingFormFamily →
  fueter_polya_condition → ValueGroupArithmetic.residue_basis_lifts_at_two_condition → ExtValProp.wronskian_product_span_inclusion → ExtValProp.valuation_extension_condition_4 → ValueGroupArithmetic.regular_derivation_fiberwise_tower_principle → valuation_polynomial_condition_22 → polynomial_reduction_condition_34
def valuation_extension_bound_2 : Prop := square_corner_absolute_value_condition → fueter_polya_condition → polynomial_reduction_condition_34 → valuation_root_condition
def valuation_derivative_condition_2 : Prop := ∀ e K G ρ, height_bound_or_relation e K → uniform_polynomial_bound_condition_2 ρ → bombieri_lang_growth_condition G → valuation_tower_compatibility_4 → PolynomialIdentityWitness → Smooth_1 →
  valuation_root_condition → valuation_extension_property_5 → weighted_polynomial_condition → local_scalar_congruence → operator_matrix_transport_and_adjoint → valuation_growth_condition_5 e K G ρ ∧ polynomial_growth_condition_3 e K G ρ

end w_arith.LevelSeven_1.ExplicitInequalities_1
