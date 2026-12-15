import P.GermEmbedding_M44345
import P.InvariantSiegelFamily_M53115
import P.ResidueModelPolynomialVectorCondition_M19499

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

variable {M r : ℕ}

def residue_polynomial_condition (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.Wei_100 B m i (f a)) ∧
    m ^ X.n ≤ v * t

def subgroup_growth_condition (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.Wei_100 B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def residue_model_polynomial_bound (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ has_negligible_height {y : Space_1 (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def bounded_coordinate_degree {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, dominant_after_coordinate_inversion τ l O → f / τ l ^ e ∈ O

def arithmetic_height_bound_of_order_conditions : Prop := ∀ (n : ℕ) (X : Mie_100 n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, bounded_coordinate_degree X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def SubspaceDegree : Prop := ∀ (g M : ℕ) (X : EquivariantResidueModel M), X.Pol_100 g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def intermediate_field_condition : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M), residue_polynomial_condition X B v →
  subgroup_growth_condition X B u → X.residue_model_polynomial_vector_condition B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def intermediate_field_degree_condition : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M),
  1 ≤ g * derivation_height X B → residue_polynomial_condition X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def coordinate_approximation_bound : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M),
  Data_1 g B e ![] → X.Pol_100 g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.Wei_100 B m i f →
    bounded_coordinate_degree (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def subgroup_growth_of_polynomial_size_bounds : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M),
  Data_1 g B e ![] → X.Pol_100 g → (∃ j, aeval X.x (B j) ≠ 0) → subgroup_growth_condition X B (G g)

def intermediate_field_extension_bound_1 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : EquivariantResidueModel M),
  Data_1 g B e ![] → X.Pol_100 g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → residue_model_polynomial_bound X B g → residue_polynomial_condition X B (G g)

def equivariant_residue_condition (Q : ∀ {M r : ℕ}, ℕ → EquivariantResidueModel M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data_1 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : EquivariantResidueModel M, 0 < X.n → Specialises_1 X.x y → (∀ ρ, Bounded_1 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count_1 B e y + Real.log |(discr F : ℝ)|)

def weierstrass_global_of_dedekind_bound : Prop := FieldExtensionData.valuation_unit_ratio_representation → arithmetic_height_bound_of_order_conditions
def number_field_extension_property_28 : Prop := FieldExtensionData.valuation_unit_ratio_representation → divisorial_derivation_height_criteria → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → bounded_derivation_and_chart_witnesses G →
  chart_good_locus G → coordinate_approximation_bound G'
def number_field_extension_hypothesis_1 : Prop := arithmetic_height_bound_of_order_conditions → SubspaceDegree → ∀ G G', Lift G G' → coordinate_approximation_bound G → subgroup_growth_of_polynomial_size_bounds G'
def intermediate_field_condition_84 : Prop := PrimeFamilyEstimates → ∀ G G', Lift G G' → (equivariant_residue_condition G fun g X B => residue_model_polynomial_bound X B g) → bombieri_lang_height_condition_16 G'

end w_arith.Brody_1
