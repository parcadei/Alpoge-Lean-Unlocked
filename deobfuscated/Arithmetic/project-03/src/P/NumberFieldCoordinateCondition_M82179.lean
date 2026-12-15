module
public import P.ProdUnitsZpow_M85517

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def torus_fourier_zero_set_lattice_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    lattice_set_condition {n | torus_fourier_sum a β n = 0}

def number_field_auxiliary_condition : Prop := rational_abc_inequality_1 → torus_fourier_zero_set_lattice_condition

def mixed_system_small_solution_bound (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      mixed_linear_system q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        mixed_linear_system q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def number_field_polynomial_condition_138 : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, mixed_system_small_solution_bound B

def uniform_auxiliary_condition : Prop := exists_abc_length_bound → number_field_polynomial_condition_138

def unary_auxiliary_bound (A : ℕ → ℕ) : Prop := abc_length_bound_spec A → mixed_system_small_solution_bound (linear_system_bound A)

def mixed_linear_solvability_computable : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      mixed_linear_system x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def number_field_polynomial_condition_100 : Prop := abc_inequality_rationals_1 → mixed_linear_solvability_computable

def multivariate_sampling_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, matrix_constraint (A i : Matrix (Fin N) (Fin N) K)) →
      lattice_set_condition {n | ∀ l, MvPolynomial.eval (fun x => matrix_power_product B A n x.1 x.2) (G l) = 0}

def number_field_polynomial_criterion_38 : Prop := rational_abc_inequality_1 → multivariate_sampling_condition

def arithmetic_size_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | formHeight_1 x ≤ B}.Finite

def finite_support_of_unit_power_products : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, supported_at_places T ((∏ i, γ i ^ e i : Kˣ) : K)

def polynomial_uniformity_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, supported_at_places T (x j)) ∧
        finite_family_additive_condition (fun j => a j * x j) I}.Finite

def polynomial_uniformity_of_abc_and_size : Prop := rational_abc_inequality_1 → arithmetic_size_condition → polynomial_uniformity_condition

def number_field_polynomial_size_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        finite_family_additive_condition (fun j => a j * (prod_units_zpow (β j) n : K)) I ∧
          ρ = normalized_unit_products β I j₀ n}.Finite

def polynomial_size_of_uniformity : Prop := finite_support_of_unit_power_products → polynomial_uniformity_condition → number_field_polynomial_size_condition

def number_field_coordinate_condition : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, finite_family_additive_condition y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def lattice_solution_set_closure : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    lattice_set_condition {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, lattice_set_condition (E i)) → lattice_set_condition (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, lattice_set_condition (E i)) → lattice_set_condition (⋂ i, E i)

def torus_zero_set_condition_of_coordinate_bounds : Prop :=
  number_field_coordinate_condition → number_field_polynomial_size_condition → lattice_solution_set_closure → torus_fourier_zero_set_lattice_condition

def number_field_mv_polynomial_degree_condition : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ matrix_entry_bound_2 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * matrix_entry_bound_2 L H * V

def number_field_mv_polynomial_height_condition : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ matrix_entry_bound_2 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def number_field_estimate_condition : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ matrix_entry_bound_2 L H ∧
      (∀ l r, |f l r| ≤ matrix_entry_bound_2 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ matrix_entry_bound_2 L H +
              L * matrix_entry_bound_2 L H * (W + D * (H + 1) * matrix_entry_bound_2 L H)

def arithmetic_dimension_condition : Prop := number_field_mv_polynomial_degree_condition → number_field_mv_polynomial_height_condition → number_field_estimate_condition

def polynomial_condition_over_number_fields : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def polynomial_growth_condition_12 (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      finite_family_additive_condition (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < unit_product_matrix_size_bound A s G P) ∧ (p i = p j → e i < e j + unit_product_matrix_size_bound A s G P)

def arithmetic_complexity_condition (A : ℕ → ℕ) : Prop := abc_length_bound_spec A → polynomial_growth_condition_12 A

def multivariate_form_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def polynomial_elimination_condition_74 (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      mixed_linear_system q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        mixed_linear_system q C C' b n' z' ∧ ∀ i, n' i ≤ polynomial_family_degree A s L H

def elimination_of_growth_and_form_conditions (A : ℕ → ℕ) : Prop :=
  number_field_estimate_condition → polynomial_condition_over_number_fields → number_field_coordinate_condition → polynomial_growth_condition_12 A → multivariate_form_condition →
    polynomial_elimination_condition_74 A

def linear_system_bound_of_elimination (A : ℕ → ℕ) : Prop :=
  polynomial_elimination_condition_74 A → number_field_estimate_condition → mixed_system_small_solution_bound (linear_system_bound A)

def number_field_sampling_condition : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    mixed_system_small_solution_bound (fun s L D H => B (s, L, D, H)) → mixed_linear_solvability_computable

def uniform_polynomial_bound_16 : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => linear_system_bound A x.1 x.2.1 x.2.2.1 x.2.2.2

def lattice_function_algebra_laws : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, lattice_function_condition_1 (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), lattice_function_condition_1 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, lattice_function_condition_1 f → lattice_function_condition_1 g → lattice_function_condition_1 (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, lattice_function_condition_1 f → lattice_function_condition_1 g → lattice_function_condition_1 (f * g)

def effective_polynomial_bound_2 : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, matrix_constraint (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        lattice_function_condition_1 fun n => MvPolynomial.eval (fun x => matrix_power_product B A n x.1 x.2) G

def uniform_number_field_bound_condition : Prop := lattice_function_algebra_laws → effective_polynomial_bound_2


def polynomial_bound_spec_3 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, supported_at_places T (β j i : K)) → ∀ n, torus_fourier_sum a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, finite_family_additive_condition (fun j => a j * (prod_units_zpow (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          formHeight_1 ![((prod_units_zpow (β j) n / prod_units_zpow (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight_1 ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T))

def binary_auxiliary_bound (A : ℕ → ℕ → ℕ) : Prop := abc_inequality_bound A → polynomial_bound_spec_3 A

def bivariate_degree_condition_6 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, supported_at_places T (x j)) →
    finite_family_additive_condition (fun j => a j * x j) I → ∀ j ∈ I,
      formHeight_1 ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight_1 ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T))

def bivariate_bound_spec (A : ℕ → ℕ → ℕ) : Prop := abc_inequality_bound A → bivariate_degree_condition_6 A

def polynomial_degree_bound_26 (A : ℕ → ℕ → ℕ) : Prop :=
  number_field_coordinate_condition → bivariate_degree_condition_6 A → polynomial_bound_spec_3 A

end w_arith.Roth_1.Subspace_1
