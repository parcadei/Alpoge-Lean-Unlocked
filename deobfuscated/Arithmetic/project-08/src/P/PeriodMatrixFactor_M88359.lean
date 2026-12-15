module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def Med_100.optional_period_coordinate (𝓑 : Med_100 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def Med_100.period_coordinate (𝓑 : Med_100 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def triple_coordinate {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def Med_100.period_matrix_factor (𝓑 : Med_100 k K) (a b : 𝓑.sta_100) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section h_arg_14533
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def Med_100.bounded_period_expansion (𝓑 : Med_100 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def Med_100.period_vector_height_condition (𝓑 : Med_100 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end h_arg_14533

def differential_product_expansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  plane_parametrization_condition k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def wronskian_triple_coordinate_expansion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), IsCurveFunctionField k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  plane_parametrization_condition k t s → plane_parametrization_condition k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        triple_coordinate (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def absolute_value_bound_52 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : Med_100 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized_1 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.bounded_period_expansion n H' 𝓑.optional_period_coordinate (𝓑.s a)) ∧
    (∃ n H', 𝓑.period_vector_height_condition n H' 𝓑.period_coordinate (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.bounded_period_expansion n H' (triple_coordinate 𝓑.optional_period_coordinate) (𝓑.period_matrix_factor a b)) ∧
    ∃ n H', 𝓑.period_vector_height_condition n H' (triple_coordinate 𝓑.period_coordinate) (𝓑.t ^ 6 * 𝓑.period_matrix_factor a b)

def linear_system_solution_height_spec : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def absolute_value_growth_condition_16 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : Med_100 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized_1 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.bounded_period_expansion (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.optional_period_coordinate i) ∧
        𝓑.period_vector_height_condition (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.period_coordinate i)) ∧
      ∀ a, 𝓑.bounded_period_expansion (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.period_vector_height_condition (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def absolute_value_iteration_bound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized_1 𝓑 P y g H → ∀ a b,
    𝓑.bounded_period_expansion (G g) (G g * (1 + H)) 𝓑.optional_period_coordinate (𝓑.s a) ∧
    𝓑.period_vector_height_condition (G g) (G g * (1 + H)) 𝓑.period_coordinate (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.bounded_period_expansion (G g) (G g * (1 + H)) (triple_coordinate 𝓑.optional_period_coordinate) (𝓑.period_matrix_factor a b) ∧
    𝓑.period_vector_height_condition (G g) (G g * (1 + H)) (triple_coordinate 𝓑.period_coordinate) (𝓑.t ^ 6 * 𝓑.period_matrix_factor a b)

def absolute_value_uniform_bound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized_1 𝓑 P y g H → ∀ (O : poi_100 F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (value_1 O 𝓑.t) ≤ 1 → ∀ l, abs_value_bound w (G g) (value_1 O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (value_1 O 𝓑.t) → ∀ l, abs_value_bound w (G g) (value_1 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def absolute_height_property : Prop := differential_product_expansion → wronskian_triple_coordinate_expansion → absolute_value_bound_52

def triple_iterate_growth_of_bombieri_lang : Prop := iterate_and_jump_growth_laws → ∀ G, Num_100 G → absolute_value_growth_condition_16 G^[3]

def triple_iterate_bound_of_growth : Prop := iterate_and_jump_growth_laws → absolute_value_bound_52 → linear_system_solution_height_spec → ∀ G, Num_100 G →
  absolute_value_growth_condition_16 G → absolute_value_iteration_bound G^[3]

def triple_iterate_uniform_bound_of_integrality : Prop := iterate_and_jump_growth_laws → ded_100 → ∀ G, Num_100 G → absolute_value_uniform_bound G^[3]

def absolute_value_bound_for_lift : Prop := iterate_and_jump_growth_laws → ded_100 → reduced_period_basis_and_differential_laws → ∀ G G', Lift G G' → chart_representation_and_extension_laws G →
  absolute_value_iteration_bound G^[9] → absolute_value_uniform_bound G^[3] → absolute_value_bound_condition_5 G'

def absolute_value_condition_93 : Prop := differential_product_expansion → wronskian_triple_coordinate_expansion → absolute_height_property → linear_system_solution_height_spec →
  triple_iterate_growth_of_bombieri_lang → triple_iterate_bound_of_growth → triple_iterate_uniform_bound_of_integrality → absolute_value_bound_for_lift → iterate_and_jump_growth_laws → number_field_polynomial_condition_21

end Corollaries_1.Curves_1
