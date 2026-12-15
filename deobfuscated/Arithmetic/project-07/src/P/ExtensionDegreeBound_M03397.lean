module
public import P.PeriodMatrixFactor_M88359

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

def extension_height_condition_1 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def extension_degree_condition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def field_generator_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def extension_generator_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def extension_degree_bound_1 (n : ℕ) : ℕ := (n + 2) ^ 12

def number_field_extension_condition_63 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ extension_degree_bound_1 n ∧ (∀ j, ht (q.coeff j) ≤ extension_degree_bound_1 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ extension_degree_bound_1 n ∧ ∀ j, ht ((c l b).coeff j) ≤ extension_degree_bound_1 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def number_field_descent_condition_15 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ extension_degree_bound_1 n ∧ (∀ j, ht (q.coeff j) ≤ extension_degree_bound_1 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ extension_degree_bound_1 n ∧ ∀ j, ht ((c l b).coeff j) ≤ extension_degree_bound_1 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def intermediate_field_basis_condition_1 : Prop := extension_height_condition_1 → field_generator_bound → number_field_extension_condition_63

def number_field_descent_of_generator_bound : Prop := extension_degree_condition_3 → field_generator_bound → number_field_descent_condition_15

def exists_reduced_period_matrix_inverse_parameter : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : Med_100 k K),
  ∃ (h_arg_6813 : Med_100 k K) (e : Fin (h_arg_6813.m + 1) ≃ Fin (𝓑.m + 1)), h_arg_6813.t = 𝓑.t⁻¹ ∧
    (∀ l, h_arg_6813.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, h_arg_6813.d l = 𝓑.d (e l)) ∧
    (∀ f, h_arg_6813.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, h_arg_6813.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (h_arg_6813.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def intermediate_field_condition_103 : Prop := extension_height_condition_1 → extension_degree_condition_3 → field_generator_bound →
  extension_generator_condition → intermediate_field_basis_condition_1 → number_field_descent_of_generator_bound → exists_reduced_period_matrix_inverse_parameter → triple_iterate_growth_of_bombieri_lang

end Corollaries_1.Curves_1
