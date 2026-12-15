module
public import P.UniformBasisBound_M57681

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement_1 Corollaries_1

def uniform_threshold_condition_1 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, UniformBasisBound e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, integer_vector_approximation X (1 / ((a : ℝ) + 1)) lo hi →
        |(substitution_size F k lo hi : ℝ) - polynomial_coefficient_norm F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def number_field_ideal_bound_2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polynomial_complexity_spec C → uniform_threshold_condition_1 (uniform_basis_bound_parameter C)

def ideal_growth_condition : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      uniform_basis_bound_parameter C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def ideal_height_condition : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), UniformBasisBound e₁ H₁ P → UniformBasisBound e₂ H₂ Q →
    UniformBasisBound (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def factor_basis_bound_spec : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → UniformBasisBound e H F →
    UniformBasisBound e (uniform_basis_polynomial_height_bound n e H) A

def number_field_ideal_condition_41 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), integral_polynomial_system_condition_1 ![A, B] →
    UniformBasisBound e H A → UniformBasisBound e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        UniformBasisBound (exponent_bound e) (polynomial_height_cutoff_2 n e H) R

def dedekind_extension_condition_53 : Prop := ideal_height_condition → number_field_ideal_condition_41

def dedekind_degree_condition_9 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), integral_polynomial_system_condition_1 G →
    (∀ i, UniformBasisBound e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        UniformBasisBound (elimination_bound_2 s e) (recursive_height_bound_2 s n e H) R

def number_field_bound_condition_2 : Prop :=
  ideal_height_condition → factor_basis_bound_spec → number_field_ideal_condition_41 → dedekind_degree_condition_9

open scoped Classical in
def dedekind_finiteness_condition_2 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          multidegree_bound n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ multidegree_bound n e * #(Icc lo hi) / L)

open scoped Classical in
def dedekind_height_condition_17 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E finite_permutation_bound e : ℕ),
    R ≠ 0 → UniformBasisBound E finite_permutation_bound R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (permutation_polynomial_bound n E finite_permutation_bound a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        integer_vector_approximation X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            elimination_bound_1 n E finite_permutation_bound e a / z * #(Icc lo hi)

def number_field_sieve_condition_1 : Prop := dedekind_finiteness_condition_2 → dedekind_height_condition_17

def uniform_degree_threshold_bound (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), integral_polynomial_system_condition_1 G →
    (∀ i, UniformBasisBound e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, integer_vector_approximation X (1 / ((a : ℝ) + 1)) lo hi →
        (integer_specialization_size G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def number_field_ideal_hypothesis : Prop :=
  ∀ n, uniform_degree_threshold_bound n (exponent_growth_step n) (elimination_step_bound n)

def number_field_extension_condition_62 : Prop :=
  uniform_degree_threshold_bound 0 (exponent_growth_step 0) (elimination_step_bound 0)

def dedekind_height_hypothesis : Prop :=
  ∀ n, uniform_degree_threshold_bound n (exponent_growth_step n) (elimination_step_bound n) →
    uniform_degree_threshold_bound (n + 1) (exponent_growth_step (n + 1)) (elimination_step_bound (n + 1))

def number_field_ideal_condition_22 : Prop :=
  dedekind_degree_condition_9 → dedekind_height_condition_17 → dedekind_height_hypothesis

def dedekind_coordinate_condition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → UniformBasisBound e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        integral_polynomial_system_condition_1 ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        UniformBasisBound e (uniform_basis_polynomial_height_bound (n + 1) e H) c ∧ UniformBasisBound e (uniform_basis_polynomial_height_bound (n + 1) e H) F₁

def number_field_height_condition_35 : Prop := factor_basis_bound_spec → dedekind_coordinate_condition

def dedekind_uniformity_condition_2 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → UniformBasisBound e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      integral_polynomial_system_condition_1 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      UniformBasisBound (exponent_degree_bound e) (coefficient_height_bound_2 n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def number_field_discriminant_condition_4 : Prop := ideal_height_condition → dedekind_uniformity_condition_2

def dedekind_degree_bound_spec (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + uniform_iteration_bound C s J

def number_field_valuation_condition_24 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polynomial_complexity_spec C → dedekind_degree_bound_spec C

def root_height_bound_of_coeff_bound : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ succ_add_basis_allowance r A * log X

def integral_splitting_condition : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ twice_rank_sq_mul_augmented_bound r A * log X

open scoped Classical in
def dedekind_height_bound_spec (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (framed_iteration_bound C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ scaled_auxiliary_rank_bound r A a

def number_field_norm_condition_4 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, finite_place_condition_9 → number_field_integrality_condition_5 → dedekind_degree_bound_spec C →
    root_height_bound_of_coeff_bound → integral_splitting_condition → dedekind_height_bound_spec C

open scoped Classical in
def dedekind_uniform_bound_spec (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), rank_degree_bound r b ≤ z → ∀ X : ℝ,
    (multivariate_growth_bound C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def number_field_integrality_condition_16 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, ideal_height_condition_3 → polynomial_lifting_condition →
    dedekind_height_bound_spec C → dedekind_uniform_bound_spec C

def local_height_threshold_condition (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    UniformBasisBound e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, integer_vector_approximation X (1 / ((a : ℝ) + 1)) lo hi →
        (integer_pair_poly_bound F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def dedekind_number_field_condition_6 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, polynomial_complexity_spec C →
    ∀ n, local_height_threshold_condition n (recursive_elimination_bound n) (iterated_elimination_bound C n)

def radical_height_condition : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, local_height_threshold_condition 0 (recursive_elimination_bound 0) (iterated_elimination_bound C 0)

def uniform_number_field_condition (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, local_height_threshold_condition n (recursive_elimination_bound n) (iterated_elimination_bound C n) →
    local_height_threshold_condition (n + 1) (recursive_elimination_bound (n + 1)) (iterated_elimination_bound C (n + 1))

def number_field_prime_condition_4 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, number_field_ideal_hypothesis → dedekind_uniform_bound_spec C →
    dedekind_coordinate_condition → dedekind_uniformity_condition_2 → uniform_number_field_condition C

def number_field_uniformity_condition_1 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, integer_vector_approximation X η lo hi →
      (integer_pair_poly_bound F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ poly_growth_bound F k z - polynomial_coefficient_norm F k ∧
      poly_growth_bound F k z - polynomial_coefficient_norm F k ≤ δ

def number_field_ideal_condition_19 : Prop :=
  polynomial_lattice_condition_2 → number_ring_arithmetic_condition_2 → number_field_uniformity_condition_1 → dedekind_number_field_condition_6 →
    number_field_ideal_bound_2

end Corollaries_1.power_nonresonance
