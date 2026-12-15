import P.ArithmeticAction_M38740
import P.PolynomialExpressionBoundMapOfMonomial_M44092
import P.NumberFieldExtensionCondition_M17326
set_option autoImplicit false

namespace ValuedPolynomial_5
open MvPolynomial Module E291425 AlgebraicCoordinates_1 AlgebraicCoordinates_1.L
noncomputable section

def coordinate_neighborhood {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : AlgebraicCoordinates_1.DifferentialLieComparison K N e) (ε : ℝ) : Set (finite_coordinate_space K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.arithmeticAction_1^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def fin_110 : Prop := ∀ N (f : MonomialPhaseOperator N) (q : P N), 2 ≤ f.d → Prime q → CommonFormallyEtaleHypersurfaceChart q → bou_100 f q → q.IsHomogeneous 1
def number_field_polynomial_condition_47 : Prop := ∀ N (f f' : MonomialPhaseOperator N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : base_field), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → bou_100 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def bounded_hypersurface_condition_2 : Prop := ∀ N (f f' : MonomialPhaseOperator N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → embedding_family_condition_1 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → ParameterIdentities γ ∨ LieFactorIsomorphism f
def arithmetic_polynomial_hypothesis_2 : Prop := fin_110 → number_field_polynomial_condition_47 → bounded_hypersurface_condition_2
def coordinate_projection_polynomial_condition : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.DifferentialLieComparison K N δ) (σ : K →+* base_field)
  (g : MonomialPhaseOperator N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → LieFactorIsomorphism g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition_1 (c * finrank ℚ K ^ c) (coordinate_neighborhood f ε)
def arithmetic_polynomial_condition_4 : Prop := fin_110 → general_position_obstruction → coordinate_projection_polynomial_condition
def eventual_linear_change_height_criterion (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : AlgebraicCoordinates_1.DifferentialLieComparison K N s)
  (X Y : Set (finite_coordinate_space K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + number_field_real_constant_1 K) ≤ U → Φ.PrimitiveElementPresentation X Y → wit_100 U X → wit_100 U Y →
    ∃ u : GL (Fin (N + 1)) K, uniform_polynomial_criterion b X fun x => ht (u.1.mulVec x) ≤ η * U
def erdos_szemeredi_pair_of_filtration : Prop := number_field_extension_condition_16 → ∀ N, 1 ≤ N → eventual_linear_change_height_criterion N
def polynomial_filtration_condition_2 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.DifferentialLieComparison K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition_1 (c * finrank ℚ K ^ κ) (coordinate_neighborhood f ε)
def polynomial_filtration_of_measure_continuity : Prop := general_position_obstruction → (∀ N, intermediate_field_boundedness N) → bounded_hypersurface_condition_2 → coordinate_projection_polynomial_condition → (∀ N, 1 ≤ N → eventual_linear_change_height_criterion N) → polynomial_filtration_condition_2
def number_field_polynomial_estimate_34 : Prop := polynomial_filtration_condition_2 → erdos_szemeredi_conjecture ∧ erdos_szemeredi_condition_2

end
end ValuedPolynomial_5
