import P.CutOutInWeight_M70309
import P.SharpAbcAllDegrees_M68735
import P.FinsumOverFiberEqBaseAddIte_M39044
import P.RelativeAt_M29007

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht tower_1)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def coordinate_polynomial_relations : Prop := polynomial_coordinate_family_condition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def coordinate_frame_condition (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_nested_mv_polynomial c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def uniform_polynomial_condition : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  coordinate_polynomial_relations 𝓛 c a → ∃ v, coordinate_frame_condition 𝓛 c a v

def has_integral_solution : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  polynomial_coordinate_family_condition T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def effective_faltings_coset_bound_candidate : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a → bounded_field_coordinates g h (a ∘ 𝓛.e) → ∃ (h_loc_4366 : PointedFieldExtension (Fin d) 0) (c' : h_loc_4366.γ → k),
    h_loc_4366.Pol_100 ((g + 2) ^ (d + 3)) ∧ coordinate_polynomial_relations h_loc_4366 c' a ∧ h_loc_4366.s + 1 = 𝓛.s ∧ height_1 c' ≤ height_1 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def uniform_estimate : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height_1 c

def field_bound_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.Pol_100 g → coordinate_polynomial_relations 𝓛 c a →
  coordinate_frame_condition 𝓛 c a v → (∀ i, Bounded_1 g (ξ i)) → bounded_field_coordinates (G g) (G g * height_1 c) (a ∘ 𝓛.e) ∨ rational_direction_condition ξ a v

def bounded_polynomial_coordinates_and_derivatives : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.Pol_100 g →
  coordinate_polynomial_relations 𝓛 c a → coordinate_frame_condition 𝓛 c a v → (∀ i, Bounded_1 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_loc_4366 : PointedFieldExtension (Fin 𝓛.s) r) (c' : h_loc_4366.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_loc_4366.s = 𝓛.s ∧ h_loc_4366.Pol_100 (2 * g + 1) ∧
    height_1 c' = height_1 c ∧ EtaleSolution h_loc_4366 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded_1 e P ∧ x l = aeval a P

def generator_and_evaluation_height_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (projective_coefficient_polynomial k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded_1 e P → ht (aeval (projective_coefficient_polynomial k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def s_integer_polynomial_condition : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → matrix_coordinate_bound (x ∘ f) (V.submatrix id f) g → matrix_coordinate_bound x V g'

def number_field_absolute_value_bound_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) →
  coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L : ℕ) * (height_1 c + number_field_bound (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) k) ≤ ht x₀ →
  bounded_field_coordinates (2 ^ 2 ^ adjusted_degree_complexity_bound d n L) (ht x₀ / (Q + 1)) (projective_coefficient_polynomial k d x₀ ∘ 𝓛.e)

def exists_s_integer_to_valuation_subring (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ adjusted_degree_complexity_bound d n L + 1) ^ d * exists_s_integer_to_valuation_subring d n s (adjusted_degree_complexity_bound d n L + d + 3) + 2) ^ 2 ^ 2 ^ adjusted_degree_complexity_bound d n L

def polynomial_degree_bound_two_params (d n : ℕ) : ℕ := 2 * exists_s_integer_to_valuation_subring d n d (d + n + 2)
def polynomial_size_bound_of_degree_and_dimension (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => adjusted_degree_complexity_bound d n L + d + 3)^[d] (d + n + 2)

def effective_coset_condition_4 : Prop := polynomial_relation_condition_1.CutOutInWeight_1 → effective_faltings_coset_bound_candidate
def factorial_growth_transfer : Prop := ∀ b G G', CoprimeSumHypotheses.SiegelGeneratorStep b G G' → Lang_1.specialized_root_height_bound G → valuation_extension_polynomial_estimate b G → uniform_estimate b G'
def arithmetic_polynomial_bound_24 : Prop := has_integral_solution → ∀ b G G', CoprimeSumHypotheses.SiegelGeneratorStep b G G' → quot_of_size_height_bound G → valuation_extension_polynomial_estimate b G →
  field_bound_condition b G'
def relative_abc_fixed_degree_reduction : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → uniform_polynomial_condition → (∀ d, field_bound_condition d (hom_congruence_of_trace_nondegenerate d 3)) → bounded_polynomial_coordinates_and_derivatives →
  generator_and_evaluation_height_bounds → s_integer_polynomial_condition → bounded_directional_polynomial_tests → arithmetic_polynomial_condition_107 → number_field_absolute_value_bound_2
def number_field_height_bound_condition : Prop := number_field_extension_condition_5 → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) → generator_and_evaluation_height_bounds → number_field_absolute_value_bound_2 →
  ∀ d n : ℕ, RelativeAt_1 d n (polynomial_degree_bound_two_params d n) (polynomial_size_bound_of_degree_and_dimension d n)
def tower_bounds_for_polynomial_degree_and_size : Prop := siegel_generator_iteration_bounds → ∀ d n : ℕ,
  polynomial_degree_bound_two_params d n ≤ tower_1 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  polynomial_size_bound_of_degree_and_dimension d n ≤ tower_1 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end w_arith.RelativeForm_1
