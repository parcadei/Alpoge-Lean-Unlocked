import P.NumberFieldCoordinateConditions_M88061
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

structure InvariantOrthogonalityConditions {n : ℕ} (X : Mie_100 n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] InvariantOrthogonalityConditions.field InvariantOrthogonalityConditions.charZero InvariantOrthogonalityConditions.algebra

def IntegralValuationPresentation (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.integral_substitution_with_unit_det (Q : System) {n : ℕ} (X : Mie_100 n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.DifferentialGenericPoint x ∧ Q.finite_lattice_configuration x ∧
  (Q.filtered_piece_le_homogeneous_image x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.con_100 (Q : System) {n : ℕ} {X : Mie_100 n} (R : InvariantOrthogonalityConditions X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.eval_weighted_homogeneous_scale R.u (algebraMap X.K R.Ω ∘ x)

def invariant_orthogonality_nonempty : Prop := ∀ (n : ℕ) (X : Mie_100 n), Nonempty (InvariantOrthogonalityConditions X)

def local_section_derivative_bound : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ IntegralValuationPresentation K O' w

def placewise_absolute_value_bound : Prop := ∀ (n : ℕ) (X : Mie_100 n) (O : ValuationSubring X.K), IsDivisorial_1 n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def divisorial_derivation_families : Prop := ∀ (n : ℕ) (X : Mie_100 n) (O : ValuationSubring X.K), IsDivisorial_1 n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), derivation_height E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), derivation_height E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def directional_valuation_estimate : Prop := ∀ (n : ℕ) (X Y : Mie_100 n) (ι : Y.K →+* X.K) (R : InvariantOrthogonalityConditions X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → IntegralValuationPresentation X.K O (R.u * algebraMap X.K R.Ω a) →
  IsDivisorial_1 n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (derivation_height R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (derivation_height Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (derivation_height R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (derivation_height Y.D u'))))

def derivation_height_integrality : Prop := ∀ (n : ℕ) (X : Mie_100 n) (R : InvariantOrthogonalityConditions X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → derivation_height R.D ξ ∈ O

def SmallPolynomialParametrization : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def divisor_space_polynomial_system_condition : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.EquivariantRadialContraction → Q.DifferentialGenericPoint x → μ ≠ 0 → Q.DifferentialGenericPoint (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.finite_lattice_configuration x → Q.finite_lattice_configuration (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) ∧
      Q.filtered_piece_le_homogeneous_image (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) = (fun z => (z.1, Q.eval_weighted_homogeneous_scale μ (ρ ∘ z.2))) '' Q.filtered_piece_le_homogeneous_image x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.rooted_direction_relation x (O.comap ρ) a → Q.rooted_direction_relation (Q.eval_weighted_homogeneous_scale μ (ρ ∘ x)) O (μ * ρ a))

def exists_cone_element_with_valuation_bound : Prop := ∀ (Q : System) (n c j k : ℕ) (X : Mie_100 n) (R : InvariantOrthogonalityConditions X) (x : Fin Q.N → X.K), Q.EquivariantRadialContraction → Q.DifferentialExactness →
  Q.integral_substitution_with_unit_det X c x → ∃ f ∈ gen (Q.con_100 R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.con_100 R x)) ∧ (Q.Num_100 (Q.con_100 R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.rooted_direction_relation (Q.con_100 R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.con_100 R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.hom_congruence_of_trace_nondegenerate c) * (Q.pow (Q.con_100 R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (derivation_height R.D ξ) ^ (j * Q.hom_congruence_of_trace_nondegenerate c + k * Q.E + 1)

def System.system_coordinate_compatibility (Q : System) {n : ℕ} {X Y : Mie_100 n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.filtered_piece_le_homogeneous_image x ∧ ι ∘ x' = Q.eval_weighted_homogeneous_scale a⁻¹ x ∧ ι ∘ z' = Q.eval_weighted_homogeneous_scale a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def exists_nonzero_frame_multiplier : Prop := ∀ (Q : System) (n c j : ℕ) (X : Mie_100 n) (x : Fin Q.N → X.K), Q.EquivariantRadialContraction → Q.DifferentialExactness → Q.integral_substitution_with_unit_det X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.eval_weighted_homogeneous_scale a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), IsDivisorial_1 n O → Q.rooted_direction_relation x O a → ∃ u, X.Le O ((j * Q.hom_congruence_of_trace_nondegenerate c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.hom_congruence_of_trace_nondegenerate c + i) * Q.W) * F) u) ∧
    ∀ (Y : Mie_100 n) (ι : Y.K →+* X.K) a z l x' z' b, Q.system_coordinate_compatibility ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.hom_congruence_of_trace_nondegenerate c + i) * Q.W) * F →
        Y.bounded_frame_representation (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.hom_congruence_of_trace_nondegenerate c + (n + 5) * Q.E + 1) * Q.W) b

def orthogonality_data_of_extension_laws : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → invariant_orthogonality_nonempty
def divisorial_derivations_of_place_bounds : Prop := uniform_test_valuation_integrality_condition → FieldExtensionData.valuation_compatibility_with_absolute_values → placewise_absolute_value_bound → divisorial_derivation_families
def directional_estimate_of_valuation_lifting : Prop := valuation_extension_property_3 → divisorial_derivation_families → directional_valuation_estimate
def cone_valuation_bound_of_polynomial_system : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → divisor_space_polynomial_system_condition → exists_cone_element_with_valuation_bound
def frame_multiplier_of_cone_bound : Prop := valuation_extension_property_3 → invariant_orthogonality_nonempty → local_section_derivative_bound → directional_valuation_estimate → derivation_height_integrality → SmallPolynomialParametrization → divisor_space_polynomial_system_condition → exists_cone_element_with_valuation_bound →
  exists_nonzero_frame_multiplier

end w_arith.PolynomialLinearAlgebra_1.Cone
