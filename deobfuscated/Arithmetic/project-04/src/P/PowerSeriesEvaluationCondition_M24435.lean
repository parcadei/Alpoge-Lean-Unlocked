import P.DerivationFinsetProd_M31363

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K
open MvPolynomial Matrix Filter

def power_series_evaluation_condition (K : Type) [Field K] (P : ∀ (α β : Type) [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (R : ℕ), ContainsSpecialLinear_1 R → smooth_transition_chain_rule K α ≤ R → smooth_transition_chain_rule K β ≤ R → P α β R

def arithmetic_valuation_condition : Prop := ∀ R (z : ℂ), is_dependent_over_set R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ is_dependent_over_set R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, is_dependent_over_set R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def local_valuation_condition_9 : Prop := (power_series_evaluation_condition ℂ fun α β _ _ R => ∀ (a : α) (b : β), dependent_automorphy_entries ℂ R a → ArithmeticProjectorData ℂ R a b → dependent_automorphy_entries ℂ (A 1 R) b) ∧
  (power_series_evaluation_condition ℝ fun α β _ _ R => ∀ (a : α) (b : β), dependent_automorphy_entries ℝ R a → ArithmeticProjectorData ℝ R a b → dependent_automorphy_entries ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), ContainsSpecialLinear_1 R → (is_dependent_over_set R z → dependent_automorphy_entries ℝ (A 1 R) z) ∧ (dependent_automorphy_entries ℝ R z → is_dependent_over_set (A 1 R) z)
def power_series_valuation_hypothesis : Prop := ∀ R (S : Set ℂ), ContainsSpecialLinear_1 R → (∀ z ∈ S, is_dependent_over_set R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, is_dependent_over_set (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, is_dependent_over_set (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def theta_field_condition : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, ContainsSpecialLinear_1 R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → finite_place_sum k η x → ArithmeticProjectorData ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    finite_place_sum k' (A 1 R * (η + 1)) z
def power_series_evaluation_valuation_condition : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, dependent_automorphy_entries ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def automorphic_norm_condition {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) : Prop := power_series_evaluation_condition K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def number_field_valuation_condition_21 : Prop := automorphic_norm_condition period_point_functional
def complex_series_automorphic_norm_condition : Prop := automorphic_norm_condition complex_series_value
def finite_valuation_hypothesis : Prop := automorphic_norm_condition complex_automorphic_norm
def field_valuation_hypothesis (K : Type) [Field K] : Prop := power_series_evaluation_condition K fun α β _ _ R => GeneratedDegreeBound K R (id : α → α) ∧ GeneratedDegreeBound K R (Prod.fst : α × β → α) ∧
  GeneratedDegreeBound K R (Prod.snd : α × β → β) ∧ (∀ b : β, dependent_automorphy_entries K R b → GeneratedDegreeBound K R fun _ : α => b) ∧
  (∀ (γ : Type) [WeightedAutomorphyFactor K γ] (f : α → β) (g : β → γ), GeneratedDegreeBound K R f → GeneratedDegreeBound K R g → GeneratedDegreeBound K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, GeneratedDegreeBound K R (f i)) →
    GeneratedDegreeBound K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ GeneratedDegreeBound K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : EvenAutomorphicFunctionConditions K) (f : α → β) S, GeneratedDegreeBound K R f → expression_bound_condition T R S → expression_bound_condition T (A 1 R) fun w a => S w (f a)
def algebraic_dependence_condition_2 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → bounded_automorphy_condition R S →
  PointedDifferentialAlgebra (A 1 R) S ∧ (valuation_subring_family_condition (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, is_dependent_over_set R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def automorphic_norm_condition_1 {K : Type} [Field K] (T : EvenAutomorphicFunctionConditions K) : Prop := power_series_evaluation_condition K fun α β _ _ R => ∀ S : T.W → α × β → Prop, expression_bound_condition T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ ArithmeticProjectorData K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → ArithmeticProjectorData K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def power_series_valuation_extension_principle : Prop := automorphic_norm_condition_1 period_point_functional
def countable_fiber_bound_principle : Prop := automorphic_norm_condition_1 complex_series_value
def power_series_local_valuation_condition : Prop := ∀ R, ContainsSpecialLinear_1 R → (∀ S : ℝ → Prop, PointedDifferentialAlgebra R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, PointedDifferentialAlgebra R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def intermediate_field_valuation_bound_7 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → PointedDifferentialAlgebra R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, is_dependent_over_set (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def half_support_integral : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), ContainsSpecialLinear_1 R → valuation_subring_family_condition R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def paired_coordinate_map_2 : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), ContainsSpecialLinear_1 R → valuation_subring_family_condition R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def span_of_bounded_automorphy : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → bounded_automorphy_condition R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | dependent_automorphy_entries ℂ (A 5 R) x}

def polynomial_matrix_kernel_and_preimage_bounds : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), ContainsSpecialLinear_1 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def mul_vec_preimage_with_coefficients_in_set : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), ContainsSpecialLinear_1 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, ZeroFreePolydisc R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def minimal_prime_count_and_generator_bounds : Prop := ∀ (α σ : Type) [WeightedAutomorphyFactor ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, ContainsSpecialLinear_1 R → smooth_transition_chain_rule ℂ α ≤ R → Fintype.card σ ≤ R →
  bounded_automorphy_condition R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (dependent_automorphy_entries ℂ R a → q = Ideal.span {f ∈ q | ZeroFreePolydisc (A 9 R) f})
def uniform_polynomial_bound_2 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end PolynomialMethods.K
