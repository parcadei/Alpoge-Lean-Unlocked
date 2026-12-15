module
public import P.FieldPointPolynomialReduction_M92373

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.polynomial_relation_condition_1
open MvPolynomial AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One
open Fintype (card)

def multivariate_elimination_condition_3 : Prop := IntegralMatrixWitness effective_growth_condition_2

def etale_solution_of_renamed_equations : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, Bounded_1 g (ρ i)) → (∀ l, x l ≠ 0) → Tangent_1 ρ x v →
    ∃ (𝓛 : PointedFieldExtension σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.Pol_100 g ∧ 𝓛.EtaleSolution x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.height_1 = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def exists_recursive_scale_inequalities : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def faltings_coset_bound_2 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), is_monotone_majorant a G → (is_arithmetic_degree_bound a G fun g => 2 ^ G g) → arithmetic_polynomial_bound_3 a G →
  arithmetic_polynomial_condition_35 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : PointedFieldExtension σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Pol_100 g → 𝓛.EtaleSolution x V A → ∑ i, logHeight₁ (x i) = H → matrix_coordinate_bound x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.height_1 ≤ H →
    Exceptional_1 (2 ^ G g) (x ∘ .inl) ∨ ∃ (h_loc_4366 : PointedFieldExtension σ r) (A' : Matrix (Fin h_loc_4366.s) (σ ⊕ Fin r) ℚ),
      h_loc_4366.Pol_100 (G^[3] g) ∧ h_loc_4366.EtaleSolution x V A' ∧ h_loc_4366.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → h_loc_4366.ρ i = rename .inr f) ∧
      h_loc_4366.height_1 ≤ 𝓛.height_1 + G^[3] g * max (2 ^ G g * 𝓛.height_1) (H / ((Q : ℝ) + 1))

def polynomial_specialization_hypothesis_1 : Prop := etale_solution_of_renamed_equations → exists_recursive_scale_inequalities → faltings_coset_bound_2 → polynomial_evaluation_bound_3

end w_arith.Variants_1.PrimeFamilyCompatibility.polynomial_relation_condition_1
