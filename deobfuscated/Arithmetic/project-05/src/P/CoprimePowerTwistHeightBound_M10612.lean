module
public import P.LogParameterIntegrality_M95130
public import P.DedekindConditionOfLocalHypotheses_M15260
public import P.ExistsChartForParameterFiber_M91011
public import P.FinitePlaceOrder_M44073

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def dedekind_ideal_hypothesis_1 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ ((1 : ℝ) / 2 - ε) ≤ (naturalRadical_1 b.natAbs : ℝ)

def dedekind_prime_hypothesis : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ (a b : ℤ) (y : ℚ), 0 < b → IsCoprime a b → y ≠ 0 →
      y ^ 2 = aeval ((a : ℚ) / (b : ℚ) ^ 2) f →
        c * max |(a : ℝ)| ((b : ℝ) ^ 2) ^ (1 - ε) ≤ (b : ℝ) ^ 2

def ideal_norm_condition : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable → ∀ S : Finset ℕ,
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ ∀ p ∈ t.2.1.natAbs.primeFactors, p ∈ S}.Finite

def ideal_factorization_condition_39 : Prop :=
  ∀ f : ℤ[X], f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    {t : ℤ × ℤ × ℚ | 0 < t.2.1 ∧ IsCoprime t.1 t.2.1 ∧ t.2.2 ≠ 0 ∧
      t.2.2 ^ 2 = aeval ((t.1 : ℚ) / (t.2.1 : ℚ) ^ 2) f ∧ integer_ideal_condition t.2.1}.Finite

def dedekind_arithmetic_condition_82 : Prop := differential_exactness_dedekind_property → dedekind_ideal_hypothesis_1

def dedekind_height_bound_5 : Prop := differential_exactness_dedekind_property → dedekind_prime_hypothesis

def dedekind_degree_bound_3 : Prop := differential_exactness_dedekind_property → ideal_norm_condition

def dedekind_norm_bound_2 : Prop := differential_exactness_dedekind_property → ideal_factorization_condition_39

def coprime_power_twist_height_bound : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m → ∀ ε > (0 : ℝ), ∃ C : ℝ,
      ∀ a b d y : ℤ, IsCoprime a b → differential_exactness f a b ≠ 0 → d * y ^ m = differential_exactness f a b →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m - ε) ≤
          C * |(d : ℝ)| ^ (1 - 1 / (m : ℝ))

def finite_rational_points_of_separable_deg_ge_five : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree →
    {p : ℚ × ℚ | p.2 ^ 2 = aeval p.1 f}.Finite

def prime_ideal_support_condition : Prop :=
  ∀ (f : ℤ[X]) (m : ℕ) (d : ℤ), (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ m →
    0 < (f.natDegree : ℝ) - 2 - (f.natDegree : ℝ) / m →
      {q : ℤ × ℤ | IsCoprime q.1 q.2 ∧ differential_exactness f q.1 q.2 ≠ 0 ∧
        ∃ y : ℤ, d * y ^ m = differential_exactness f q.1 q.2}.Finite

open Classical in
def intermediate_field_family_finiteness : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 5 ≤ f.natDegree → ∀ ε > (0 : ℝ), ∃ C : ℝ,
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ => Squarefree d ∧
        ∃ a b y : ℤ, IsCoprime a b ∧ y ≠ 0 ∧ d * y ^ 2 = differential_exactness f a b).card : ℕ) : ℝ) ≤
          C * (X : ℝ) ^ (2 / ((f.natDegree : ℝ) - 4) + ε)

def dedekind_discriminant_bound_1 : Prop := differential_exactness_dedekind_property → coprime_power_twist_height_bound

def dedekind_valuation_condition_14 : Prop := differential_exactness_dedekind_property → finite_rational_points_of_separable_deg_ge_five

def dedekind_ideal_condition_31 : Prop := differential_exactness_dedekind_property → prime_ideal_support_condition

def dedekind_prime_condition_8 : Prop := differential_exactness_dedekind_property → intermediate_field_family_finiteness

def dedekind_index_bound (k n : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def number_field_integrality_condition_48 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((k : ℝ) - 1 - ε) ≤ (naturalRadical_1 (dedekind_index_bound k n) : ℝ)

def dedekind_residue_condition_4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((k : ℝ) - 1 - ε) * log n / log 4 ≤ (log_parameter_integrality (dedekind_index_bound k n) : ℝ)

def ideal_extension_condition_3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | 1 ≤ n ∧ integer_ideal_condition (dedekind_index_bound k n : ℤ)}.Finite

def ideal_contraction_condition_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → {n : ℕ | k ≤ n ∧ integer_ideal_condition (n.choose k : ℤ)}.Finite

def dedekind_valuation_condition_10 : Prop := differential_exactness_dedekind_property → number_field_integrality_condition_48

def dedekind_integrality_condition_12 : Prop := differential_exactness_dedekind_property → dedekind_residue_condition_4

def dedekind_residue_condition_6 : Prop := differential_exactness_dedekind_property → ideal_extension_condition_3

def dedekind_extension_condition_73 : Prop := differential_exactness_dedekind_property → ideal_contraction_condition_1

def dedekind_ramification_condition_1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → {q : (ℕ × ℕ) × (ℕ × ℕ) | 0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧ q.1 ≠ q.2 ∧
    ∀ i < k, naturalRadical_1 (q.1.1 + i * q.1.2) = naturalRadical_1 (q.2.1 + i * q.2.2)}.Finite

def dedekind_factorization_condition_6 : Prop := differential_exactness_dedekind_property → dedekind_ramification_condition_1

def dedekind_degree_condition_7 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ a : ℕ, 2 ≤ a → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval ((a : ℤ) ^ n) ≠ 0 →
      c * (a : ℝ) ^ ((n : ℝ) * ((f.natDegree : ℝ) - ε)) ≤ (naturalRadical_1 (f.eval ((a : ℤ) ^ n)).natAbs : ℝ)

def dedekind_discriminant_condition_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.eval 0 ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ c > (0 : ℝ), ∀ n : ℕ, f.eval (n.factorial : ℤ) ≠ 0 →
      c * (n.factorial : ℝ) ^ ((f.natDegree : ℝ) - ε) ≤ (naturalRadical_1 (f.eval (n.factorial : ℤ)).natAbs : ℝ)

def dedekind_height_condition_46 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ S : Finset ℕ,
    {x : ℤ | f.eval x ≠ 0 ∧ ∀ p ∈ (f.eval x).natAbs.primeFactors, p ∈ S}.Finite

def dedekind_local_condition_7 : Prop := differential_exactness_dedekind_property → dedekind_degree_condition_7

def dedekind_global_condition_2 : Prop := differential_exactness_dedekind_property → dedekind_discriminant_condition_1

def dedekind_uniform_bound_6 : Prop := differential_exactness_dedekind_property → dedekind_height_condition_46

def number_field_dedekind_domain_condition : Prop :=
  ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ x y A B : ℤ, y ^ 2 = x ^ 3 + A * x + B → x * y * A * B ≠ 0 →
      MvPolynomial.eval ![y ^ 2, -x ^ 3, -(A * x), -B] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(A : ℝ)| ^ ((1 : ℝ) / 2)) (|(B : ℝ)| ^ ((1 : ℝ) / 3)) ^ (10 + ε)

def ideal_cardinality_condition : Prop := primitive_zero_sum_radical_bound → number_field_dedekind_domain_condition

def ideal_condition_for_field (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α β a b : F, α ≠ 0 → β ≠ 0 → a ≠ 0 → b ≠ 0 → (∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, a * α ^ n + b * β ^ n ≠ 0 →
      (1 - ε) * n * ht (α / β) - C ≤
        (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α = 1 ∧ v.valuation F β = 1 ∧
          v.valuation F a = 1 ∧ v.valuation F b = 1 ∧ v.valuation F (a * α ^ n + b * β ^ n) < 1),
            log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def prime_condition_for_field (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ α : F, α ≠ 0 → (∀ k : ℕ, 0 < k → α ^ k ≠ 1) →
    {v : HeightOneSpectrum (𝓞 F) | ∃ n : ℕ, 0 < n ∧ v.valuation F (α ^ n - 1) = WithZero.exp (-1 : ℤ)}.Infinite

def lucas_sequence (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucas_sequence P Q (n + 1) - Q * lucas_sequence P Q n

def uniform_ideal_condition : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → Q ≠ 0 → P ^ 2 ≠ 0 → P ^ 2 ≠ Q → P ^ 2 ≠ 2 * Q → P ^ 2 ≠ 3 * Q →
    P ^ 2 ≠ 4 * Q → {n : ℕ | integer_ideal_condition (lucas_sequence P Q n)}.Finite

def dedekind_finiteness_condition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], abc_height_radical_bound F → ideal_condition_for_field F

def dedekind_polynomial_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], abc_height_radical_bound F → prime_condition_for_field F

def dedekind_parameter_bound : Prop := Uniform_1 → uniform_ideal_condition

def dedekind_bound_condition_3 : Prop :=
  ∃ C : ℝ, ∀ (k : ℤ) (S : Finset ℕ) (a b c : ℤ), k ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ k) →
    (∀ p ∈ S, p.Prime) → 0 < b → IsCoprime a b → (∀ p ∈ b.natAbs.primeFactors, p ∈ S) →
      c ^ 2 = a ^ 3 + k * b ^ 6 →
        log (max |(a : ℝ)| ((b : ℝ) ^ 2)) ≤ C * (log (naturalRadical_1 k.natAbs) + ∑ p ∈ S, log (p : ℝ) + 1)

def dedekind_arithmetic_criterion_5 : Prop := szpiro_conjecture_1 → dedekind_bound_condition_3

end Corollaries_1
