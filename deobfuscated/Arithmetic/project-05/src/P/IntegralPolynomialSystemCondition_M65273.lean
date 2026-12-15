module
public import P.IdealHeightCondition_M49717

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset Real Filter NumberField IsDedekindDomain Module AbcStatement_1

def integral_polynomial_system_condition_1 {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ q : MvPolynomial (Fin n) ℚ, (∀ i, q ∣ (G i).map (Int.castRingHom ℚ)) → IsUnit q

open scoped Classical in
def integer_specialization_size {n s : ℕ} (G : Fin s → MvPolynomial (Fin n) ℤ) (z : ℕ)
    (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)}

def polynomial_system_box_sieve_bound (n : ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ), integral_polynomial_system_condition_1 G →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
      integer_vector_approximation X η a b → (integer_specialization_size G z a b : ℝ) ≤ C / z * #(Icc a b)

def height_upper_bound : Prop := ∀ n, polynomial_system_box_sieve_bound n

open scoped Classical in
def polynomial_box_zero_count_bounds : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 → ∃ C : ℝ,
    (∀ (p : ℕ) (a b : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((b i - a i : ℤ) : ℝ)) →
        (#{y ∈ Icc a b | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ C * #(Icc a b) / p) ∧
    (∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      (#{y ∈ Icc a b | MvPolynomial.eval y R = 0} : ℝ) ≤ C * #(Icc a b) / L)

def coprime_system_eliminant_exists : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ), integral_polynomial_system_condition_1 G →
    ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ),
      R ≠ 0 ∧ ∑ i, u i * G i = MvPolynomial.rename Fin.succ R

open scoped Classical in
def height_lower_bound : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ), R ≠ 0 →
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin (n + 1) → ℤ,
      integer_vector_approximation X η a b →
        (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
            (∃ j, ¬ (p : ℤ) ∣
              MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
            (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤ C / z * #(Icc a b)

def ideal_arithmetic_condition_2 : Prop := polynomial_box_zero_count_bounds → height_lower_bound

def height_comparison_3 : Prop :=
  ∀ n, polynomial_system_box_sieve_bound n → polynomial_system_box_sieve_bound (n + 1)

def ideal_prime_condition : Prop :=
  coprime_system_eliminant_exists → height_lower_bound → height_comparison_3

def height_upper_bound_of_comparison : Prop := height_comparison_3 → height_upper_bound

def finite_place_condition_9 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (α : K) (f u v : ℤ[X]) (D m : ℤ) (p : ℕ), p.Prime →
    aeval α f = 0 → u * f + v * derivative f = Polynomial.C D →
    ¬ (p : ℤ) ∣ D * f.leadingCoeff → (p : ℤ) ^ 2 ∣ f.eval m →
      ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → w.valuation K (α - m) < 1 →
        w.valuation K (α - m) ≤ WithZero.exp (-2)

def number_field_integrality_condition_5 : Prop :=
  ∀ (f : ℤ[X]) (m : ℤ) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → (p : ℤ) ∣ f.eval m →
    f.eval m ≠ 0 → ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
      ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
        ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (α - m) < 1

def finite_place_approximation_count_bound : Prop :=
  ∀ (s J : ℕ), ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤ 3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + C

def finite_place_estimate_of_dedekind_prime : Prop := differential_exactness_dedekind_prime_condition → finite_place_approximation_count_bound

def dedekind_uniformity : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ c * log X

def log_discr_bound_of_generating_root : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ c * log X

open scoped Classical in
def ideal_norm_estimate_1 : Prop :=
  ∀ (r : ℕ) (A η : ℝ), 0 < η → ∃ j₀ : ℕ, ∀ J : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ j₀

def ideal_norm_estimate_of_local_bounds : Prop :=
  finite_place_condition_9 → number_field_integrality_condition_5 → finite_place_approximation_count_bound → dedekind_uniformity →
    log_discr_bound_of_generating_root → ideal_norm_estimate_1

open scoped Classical in
def valuation_sum_bound_3 : Prop :=
  ∀ (r : ℕ) (A η δ : ℝ), 0 < η → 0 < δ → ∃ z₀ : ℕ, ∀ z ≥ z₀, ∃ X₀ : ℝ, ∀ X ≥ X₀,
    ∀ (f u v : ℤ[X]) (D a : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
        (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

def valuation_sum_bound_of_ideal_norm_estimate : Prop :=
  ideal_height_condition_3 → polynomial_lifting_condition → ideal_norm_estimate_1 → valuation_sum_bound_3

def squarefree_polynomial_content_decomposition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
      F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
      Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
      integral_polynomial_system_condition_1 ![MvPolynomial.rename Fin.succ c, F₁] ∧
      ∀ q : MvPolynomial (Fin n) ℚ,
        MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q

def squarefree_bezout_system_condition : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ), Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      integral_polynomial_system_condition_1 ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁]

def ideal_bound_condition : Prop := separable_derivative_bezout_condition → squarefree_bezout_system_condition

def number_field_index_condition (n : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin n) ℤ, Squarefree (F.map (Int.castRingHom ℚ)) → polynomial_admissibility F

def global_height_estimate_2 : Prop := ∀ n, number_field_index_condition n → number_field_index_condition (n + 1)

def ideal_uniformity_condition : Prop :=
  height_upper_bound → valuation_sum_bound_3 → squarefree_polynomial_content_decomposition → squarefree_bezout_system_condition →
    global_height_estimate_2

def uniform_height_estimate_2 : Prop := ∀ n, number_field_index_condition n

def ideal_specialization_condition : Prop := global_height_estimate_2 → uniform_height_estimate_2

def dedekind_integrality_condition_30 : Prop := polynomial_index_of_admissibility → uniform_height_estimate_2 → squarefree_polynomial_power_free_asymptotic

end Corollaries_1.power_nonresonance
