module
public import P.DerivationExtensionCriterion_M12791
public import P.UniformSectionFrameBounds_M55377
public import P.DifferentialPointConfiguration_M63776
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime w_arith.V.bombieri_lang_height_hypothesis
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (AbsoluteValueExtensionLaws)
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent exists_joint_modular_model derivations_and_finite_family_condition joint_modular_model_polynomial_relation polynomial_reduction_condition)
open Fintype (card)
variable (G : ℕ → ℕ)

def polynomial_family_condition : Prop := ∀ (X : AnalyticLocalSection) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.ArithmeticScaleConditions g (G e) J → X.rational_derivation_family_condition g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.SeparatedBasisData (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.PrimePowerFiberScaling e Φ → X.derivation_bound_condition E Φ v Λ → X.derivation_bound_condition E Φ v' Λ

def polynomial_degree_condition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), derivations_and_finite_family_condition v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => exists_eventual_affine_exponent (v ∘ a b) (x l)).det ≠ 0

def algebraic_size_bound_for_derivations : Prop := ∀ (X : AnalyticLocalSection) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.Pol_100 g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, Alg_102 g X.y (u a (X.T i))) → Alg_102 g X.y x →
    Alg_102 (G g) X.y (exists_eventual_affine_exponent u x)

def derivation_bound_or_coordinate_selection : Prop := ∀ (X : AnalyticLocalSection) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.Pol_100 g →
  X.SeparatedBasisData g v → k ≤ g → X.genus_indexed_derivation_family_condition (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, derivations_and_finite_family_condition v (exists_joint_modular_model (k := k) (X.T ∘ i))

def bounded_polynomial_representation_of_derivatives : Prop := ∀ (X : AnalyticLocalSection) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.Pol_100 g → X.SeparatedBasisData g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, Alg_102 (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ Bounded_1 (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b)

def reduction_polynomial_relation_condition : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : AnalyticLocalSection) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.SeparatedBasisData g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, rational_place_norm w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b)) = 0

def number_field_height_condition_5 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v →
    X.derivation_bound_condition E Φ v Λ → X.compact_chart_density_gluing E Φ v ≤ r * Λ + G r

def polynomial_support_condition : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v → subgroup_growth_condition g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.PrimePowerFiberScaling (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, rational_place_norm w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        rational_place_norm w (X.z.val (exists_eventual_affine_exponent (fun j => ∑ b, c (a j) b • v b) x)) * X.local_derivation_bound_1 E Φ v w ^ 2 ^ m ≤
          X.local_derivation_bound_1 E Φ' v w ^ 2 ^ m

def polynomial_relation_condition_3 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : FieldValuedPoint K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, exists_eventual_affine_exponent (v ∘ a) h ∈ z.A ∧ (∀ j b, exists_eventual_affine_exponent (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, exists_eventual_affine_exponent (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (exists_eventual_affine_exponent (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (exists_eventual_affine_exponent (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (exists_eventual_affine_exponent (v ∘ a) (x l))

def polynomial_coefficient_condition_14 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.ArithmeticScaleConditions g (G g) J →
  X.PrimePowerFiberScaling g Φ → X.SeparatedBasisData g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.derivation_bound_condition E Φ v (-Λ) →
  (∀ w b, rational_place_norm w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.PrimePowerFiberScaling (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.compact_chart_density_gluing E Φ' v - X.compact_chart_density_gluing E Φ v) + G g

def polynomial_expansion_condition_2 : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ), X.Pol_100 g →
  (∀ ξ : Fin X.s → X.K, (∀ i, Alg_102 g X.y (ξ i)) → der_108 X.D ξ ≠ 0 → ∃ D, derivation_coordinates_over_intermediate_field X.κ D ξ ∧ X.SeparatedBasisData (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, Alg_102 g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, FieldExtensionData.derivation_coordinate_condition X.κ D t ∧ X.SeparatedBasisData (G g) D

def polynomial_substitution_condition_4 : Prop := ∀ (X : AnalyticLocalSection) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.Pol_100 g → b + r = X.s → FieldExtensionData.derivation_coordinate_condition X.κ D t → X.SeparatedBasisData g D → X.SeparatedBasisData g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ Alg_102 (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), derivation_coordinates_over_intermediate_field X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ adjoin_coordinates X.κ t) →
        (der_108 D τ * der_108 v (ξ ∘ B')) ^ 2 = (Δ * der_108 X.D ξ * der_108 (D' ∘ B) τ) ^ 2

open Classical in
def place_contribution (X : AnalyticLocalSection) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (rational_place_norm w (X.z.val (der_108 D τ))) -
    w.elim 0 fun q => if ∃ k, rational_place_norm w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def reduction_polynomial_extension_condition : Prop := ∀ (X : AnalyticLocalSection) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.Wro_100 G g J → AlgebraicIndependent X.κ t → (∀ k, Alg_102 g X.y (t k)) →
  FieldExtensionData.derivation_coordinate_condition X.κ D t → (∀ w, der_108 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ adjoin_coordinates X.κ t ∧ Alg_102 g X.y (τ w k)) →
    (Function.support fun w => place_contribution X D (τ w) w).Finite ∧ ∑ᶠ w, place_contribution X D (τ w) w ≤ J / (g + 1)

def polynomial_elimination_condition_12 : Prop := ∀ (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.ArithmeticScaleConditions g (G g) J → X.PrimePowerFiberScaling g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, Alg_102 g X.y (t k)) → FieldExtensionData.derivation_coordinate_condition X.κ D t → X.SeparatedBasisData g D →
  X.SeparatedBasisData g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, der_108 D τ ≠ 0 ∧
    (∀ k, τ k ∈ adjoin_coordinates X.κ t ∧ Alg_102 (G g) X.y (τ k)) ∧
      Real.log (X.local_derivation_bound_1 E Φ X.D w) + Real.log (rational_place_norm w Δ) ≤ Real.log (X.local_derivation_bound_1 E Φ v w) + place_contribution X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def polynomial_family_of_lift : Prop := arithmetic_field_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_absolute_value_condition_4 G →
  polynomial_family_condition G'
def degree_condition_of_polynomial_reduction : Prop := polynomial_reduction_condition → polynomial_degree_condition_12
def multivariate_degree_of_theta_locus : Prop := ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G → algebraic_size_bound_for_derivations G'
def polynomial_identity_of_lift_and_degree : Prop := arithmetic_field_extension_condition → polynomial_degree_condition_12 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  algebraic_size_bound_for_derivations G → derivation_bound_or_coordinate_selection G'
def polynomial_relation_of_lift_and_prime_abs : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → prime_absolute_value_condition_4 G → bounded_polynomial_representation_of_derivatives G'
def number_field_extension_of_elimination : Prop := ∀ G G', Lift G G' → ded_100 G → prime_absolute_value_condition_4 G → bounded_polynomial_representation_of_derivatives G → reduction_polynomial_relation_condition G'
def height_condition_of_lift_and_prime_abs : Prop := AbsoluteValueExtensionLaws → prime_abs_condition → ∀ G G', Lift G G' → prime_absolute_value_condition_2 G → number_field_height_condition_5 G'
def polynomial_support_of_lift : Prop := AbsoluteValueExtensionLaws → logarithmic_sum_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_absolute_value_condition_4 G →
  prime_absolute_value_condition_2 G → algebraic_size_bound_for_derivations G → polynomial_support_condition G'
def coefficient_condition_of_degree_and_support : Prop := AbsoluteValueExtensionLaws → polynomial_relation_condition_3 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_absolute_value_condition_4 G →
  prime_absolute_value_condition_2 G → algebraic_size_bound_for_derivations G → polynomial_support_condition G → polynomial_coefficient_condition_14 G'
def field_extension_of_theta_locus : Prop := polynomial_degree_condition_12 → ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_absolute_value_condition_2 G →
  algebraic_size_bound_for_derivations G → polynomial_family_condition G → derivation_bound_or_coordinate_selection G → reduction_polynomial_relation_condition G → number_field_height_condition_5 G → polynomial_coefficient_condition_14 G →
  number_field_extension_condition_15 G'
def polynomial_expansion_of_lift : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → arithmetic_field_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → polynomial_expansion_condition_2 G'
def multivariate_coefficient_bound : Prop := arithmetic_field_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → polynomial_substitution_condition_4 G'
def polynomial_extension_of_lift : Prop := wronskian_product_bounds_transfer → number_field_arithmetic_condition_7 → derivation_commutes_with_field_embedding → intermediate_field_iteration_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  ded_100 G → HeightTransfer_1.adapted_basis_valuation_condition G → exponential_integrability_inequality.intermediate_field_condition_33 G → iterate_bound_intermediate_field_condition G → reduction_polynomial_extension_condition G'
def polynomial_elimination_of_lift : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_absolute_value_condition_4 G → prime_absolute_value_condition_2 G →
  polynomial_expansion_condition_2 G → polynomial_substitution_condition_4 G → HeightTransfer_1.jacobian_norm_or_unit_coordinates G → polynomial_elimination_condition_12 G'
def mv_polynomial_reduction_condition_1 : Prop := wronskian_product_bounds_transfer → AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → ded_100 G → prime_absolute_value_condition_2 G → polynomial_expansion_condition_2 G →
  reduction_polynomial_extension_condition G → polynomial_elimination_condition_12 G → chart_gluing_field_extension_condition G'

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
