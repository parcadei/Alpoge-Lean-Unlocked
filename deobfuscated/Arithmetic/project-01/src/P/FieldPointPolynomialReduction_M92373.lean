module
public import P.PolynomialSizeBounds_M93015
public import P.LocalPolynomialBound_M85934
public import P.CutOutInWeight_M70309
public import P.TowerConstants_M84017

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial NumberField AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def arithmetic_polynomial_condition_35 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A → (bounded_field_coordinates g h fun i => x (.inl (𝓛.e i))) →
    ∃ (h_loc_4366 : PointedFieldExtension σ r) (A' : _), h_loc_4366.Pol_100 (G g) ∧ h_loc_4366.EtaleSolution x V A' ∧ h_loc_4366.s < 𝓛.s ∧ h_loc_4366.height_1 ≤ 𝓛.height_1 + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → h_loc_4366.ρ i = rename .inr f

def polynomial_height_condition_3 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : PointedFieldExtension σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.Pol_100 g → 𝓛.EtaleSolution x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.height_1

def uniform_polynomial_degree_condition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded_1 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent_1 ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  matrix_coordinate_bound x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional_1 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def polynomial_height_condition_69 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, coordinate_minor x v (a w) ≠ 0) →
  (∀ w, coordinate_minor x v (b w) ≠ 0) →
    matrix_coordinate_bound x' (Matrix.of v') (adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b - card σ ^ 2)

def number_field_polynomial_condition_140 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, Bounded_1 g (ρ i)) → Tangent_1 ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded_1 (2 * g) (ρ' i)) ∧ Tangent_1 ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def scaled_polynomial_size_le_degree_growth : Prop := ∀ g : ℕ, let Z := ((power_growth_bound (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ tower_1 3 (10 ^ 15 * (g + 1) ^ 5)

def polynomial_condition_of_siegel_step : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → ∀ a G G', SiegelGeneratorStep a G G' → arithmetic_polynomial_condition_35 a G'
def siegel_generator_lifting : Prop := ∀ a G G', SiegelGeneratorStep a G G' → Lang_1.specialized_root_height_bound G → valuation_extension_polynomial_estimate a G → polynomial_height_condition_3 a G'
def polynomial_evaluation_bound_3 : Prop := ∀ a G, is_monotone_majorant a G → (is_arithmetic_degree_bound a G fun g => 2 ^ G g) → arithmetic_polynomial_bound_3 a G → arithmetic_polynomial_condition_35 a G →
  polynomial_height_condition_3 a G → uniform_polynomial_degree_condition a G
def field_point_polynomial_reduction : Prop := weighted_order_bound.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition → weighted_order_bound.Moc_101.det_rank_one_update_bound → polynomial_height_condition_69
def has_integral_coefficients : Prop := siegel_generator_iteration_bounds → has_negligible_height.height_approximation_condition_1 → IntegralMatrixWitness quot_of_size_height_bound → IntegralMatrixWitness effective_growth_condition_2 → polynomial_height_condition_69 → number_field_polynomial_condition_140 →
  scaled_polynomial_size_le_degree_growth → (∀ a, uniform_polynomial_degree_condition a (power_growth_bound a)^[9 ^ 9]) → local_polynomial_bound_1
def number_field_polynomial_condition_84 : Prop := local_polynomial_bound_1 → number_field_polynomial_condition_224

end w_arith.V.CoprimeSumHypotheses
