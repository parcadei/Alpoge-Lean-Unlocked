module
public import P.SharpInequalityAt_M24050

@[expose] public section

noncomputable section
namespace w_arith.Superelliptic_1
open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

section
variable {F : Type} [Field F] [NumberField F]

def mvp_100 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def dedekind_constant : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def Num_100 {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def projective_height {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ Num_100 b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def mem_bounded_power_span {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, Num_100 b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def Hyperbolic_1 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def valuation_condition_at_pair (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic_1 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * dedekind_constant F + 200 * m ^ 2 * (mvp_100 f + 1) + C

def IndependentTriple : Prop := ∀ m d, ∃ C, valuation_condition_at_pair m d C
def dedekind_extension_condition_85 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, valuation_condition_at_pair m d (C m d)

def uniform_arithmetic_estimate (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAt_1 d ε C

def dedekind_domain_condition_27 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → mem_bounded_power_span b 2 α x → uniform_arithmetic_estimate (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (projective_height b + dedekind_constant F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def number_field_extension_condition_139 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → mem_bounded_power_span b 3 α x → uniform_arithmetic_estimate (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (projective_height b + dedekind_constant F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def fractional_ideal_condition_5 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → mem_bounded_power_span b n α x →
    uniform_arithmetic_estimate (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (projective_height b + dedekind_constant F + 1) + C + 3 * ∑ i, ht (α i) + 10

def prime_ideal_condition_31 : Prop := ∀ (m d : ℕ) (C : ℝ), uniform_arithmetic_estimate (54 * m.factorial * d) (1 / 67) C → valuation_condition_at_pair m d (17 * C)

def UniformBoxBounds : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def ideal_norm_condition_18 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def dedekind_arithmetic_condition_30 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    dedekind_constant L ≤ dedekind_constant F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def ramification_condition_2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, Num_100 b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    projective_height (algebraMap F L ∘ b) + dedekind_constant L ≤ projective_height b + dedekind_constant F + Real.log n
def dedekind_height_condition_41 : Prop := ideal_norm_condition_18 → dedekind_arithmetic_condition_30 → ramification_condition_2

def dedekind_height_hypothesis_1 : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, Num_100 b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      projective_height (algebraMap F L ∘ b) + dedekind_constant L ≤ projective_height b + dedekind_constant F + k * Real.log n
def dedekind_prime_condition_19 : Prop := ramification_condition_2 → dedekind_height_hypothesis_1

def number_field_discriminant_condition_2 : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), mem_bounded_power_span b n α x →
    mem_bounded_power_span (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def Wro_100 {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def log_radical_bound_of_wronskian_products : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, Num_100 b v → Wro_100 (v.valuation F) k u) →
    logarithmicRadical_1 u ≤ projective_height b + (3 * ht u + Real.log 2) / k

def number_field_ideal_condition_17 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    Wro_100 v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def dedekind_norm_condition_18 : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    Wro_100 v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def dedekind_ideal_condition_27 : Prop := UniformBoxBounds → dedekind_height_hypothesis_1 → number_field_discriminant_condition_2 → log_radical_bound_of_wronskian_products → number_field_ideal_condition_17 → dedekind_domain_condition_27
def dedekind_extension_hypothesis_1 : Prop := UniformBoxBounds → dedekind_height_hypothesis_1 → number_field_discriminant_condition_2 → log_radical_bound_of_wronskian_products → dedekind_norm_condition_18 → number_field_extension_condition_139
def dedekind_discriminant_condition : Prop := UniformBoxBounds → log_radical_bound_of_wronskian_products → fractional_ideal_condition_5

def prime_power_window_dedekind_height_condition : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    dedekind_constant L ≤ dedekind_constant F + f.natDegree * (mvp_100 f + 2)
def dedekind_local_condition_10 : Prop := UniformBoxBounds → ideal_norm_condition_18 → dedekind_arithmetic_condition_30 → prime_power_window_dedekind_height_condition

def dedekind_bound_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ mvp_100 f + 1) ∧ dedekind_constant L ≤ dedekind_constant F + f.natDegree ^ 2 * (mvp_100 f + 2)
def number_field_uniformity_1 : Prop := UniformBoxBounds → prime_power_window_dedekind_height_condition → dedekind_bound_1

def number_field_factorization_condition : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ projective_height b ∧ projective_height b ≤ 2 * ∑ i, ht (b i)

def dedekind_global_condition : Prop := UniformBoxBounds → dedekind_bound_1 → number_field_factorization_condition → dedekind_domain_condition_27 → number_field_extension_condition_139 → fractional_ideal_condition_5 → prime_ideal_condition_31
def relation_witt_subring : Prop := prime_ideal_condition_31 → (abc_field_inequality → IndependentTriple) ∧ (field_abc_bound → dedekind_extension_condition_85)

end w_arith.Superelliptic_1
