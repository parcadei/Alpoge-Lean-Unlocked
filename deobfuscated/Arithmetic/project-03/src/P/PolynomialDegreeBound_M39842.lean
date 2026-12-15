module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)
open Fintype (card)

def polynomial_relation_condition_123 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.EquivariantDomainMap X L f → 𝒢.EquivariantDomainMap X' L' f) ∧
  (2 ≤ X → 𝒢.IndependentTriple X L 𝒢.D ∧ ∀ i, 𝒢.EquivariantDomainMap X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → projective_point_field_condition X (size L) P →
      𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval y P)) ∧
  (∀ f, 𝒢.ArithmeticScaleConditions a X L 0 → 𝒢.EquivariantDomainMap X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 → 𝒢.EquivariantDomainMap X L f →
    (∀ i, 𝒢.EquivariantDomainMap X L (v (𝒢.T i))) → 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v f)) ∧
  ∀ L' J, 𝒢.Wro_100 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.Wro_100 a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + submodule_dimension_bound_of_span a₁ k ≤ L' → 𝒢.ArithmeticScaleConditions a₁ X L₁ k) ∧
      ∀ k, L₁ + submodule_dimension_bound_of_span a₁ k < L' → 𝒢.ArithmeticScaleConditions a₁ (X ^ 2 ^ size L₁) L₁ k

def polynomial_lift_condition_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.EquivariantDomainMap X L f → 𝒢.EquivariantDomainMap X' L' f

def polynomial_degree_bound_4 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.IndependentTriple X L 𝒢.D ∧ ∀ i, 𝒢.EquivariantDomainMap X L (𝒢.T i)

def degree_bound_polynomial_presentation_condition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def degree_bound_polynomial_system_condition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → projective_point_field_condition X (size L) P →
      𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval y P)

def polynomial_variable_bound_2 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.ArithmeticScaleConditions a X L 0 → 𝒢.EquivariantDomainMap X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def degree_bound_polynomial_elimination_condition : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.EquivariantDomainMap X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.EquivariantDomainMap X (L + 1) f⁻¹

def mv_polynomial_specialization_condition : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → Sized_1 X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, projective_point_field_condition X (size (L + 1)) Q ∧
      (∀ o, projective_point_field_condition X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def polynomial_support_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def polynomial_degree_condition_96 : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.ArithmeticScaleConditions a X L 2 → 𝒢.EquivariantDomainMap X L f →
    (∀ i, 𝒢.EquivariantDomainMap X L (v (𝒢.T i))) → 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v f)

def uniform_wronskian_product_bounds : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.Wro_100 a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.Wro_100 a₁ X L₁ L₁' J

def arithmetic_scale_conditions_of_genus_bound : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.Wro_100 a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + submodule_dimension_bound_of_span a₁ k ≤ L' → 𝒢.ArithmeticScaleConditions a₁ X L₁ k) ∧
    (L₁ + submodule_dimension_bound_of_span a₁ k < L' → 𝒢.ArithmeticScaleConditions a₁ (X ^ 2 ^ size L₁) L₁ k)

def polynomial_degree_condition_123 : Prop := absolute_value_integrality_condition_1 → degree_bound_polynomial_system_condition
def polynomial_presentation_of_valuation : Prop := FieldExtensionData.absolute_value_valuation_condition_1 → degree_bound_polynomial_presentation_condition
def is_polynomial_specialization : Prop := polynomial_lift_condition_2 → polynomial_degree_bound_4 → degree_bound_polynomial_presentation_condition →
  degree_bound_polynomial_system_condition → polynomial_variable_bound_2 → degree_bound_polynomial_elimination_condition → mv_polynomial_specialization_condition → polynomial_support_bound → polynomial_degree_condition_96
def multivariate_polynomial_hypothesis : Prop := FieldExtensionData.absolute_value_valuation_condition_1 → absolute_value_integrality_condition_1 → polynomial_relation_condition_123

end w_arith.V.number_field_polynomial_2
