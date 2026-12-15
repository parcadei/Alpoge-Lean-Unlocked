module
public import P.DedekindIntegralityCondition_M09629

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def bounded_degree_values (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def weighted_derivative_term (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def iterate_weighted_derivative (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => weighted_derivative_term D t r (n + 1) i ∘ iterate_weighted_derivative D t r i n

def valuation_transition (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => valuation_transition D t r n M ∘ iterate_weighted_derivative D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def exists_denominator_ne_zero_at_zero : Prop := ∀ G : ℕ → ℕ, Num_100 G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K →
  IntegralProjectiveFamily P₀ t₀ y₀ → DegreeLe_1 P₀ g → height_1 P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), IntegralProjectiveFamily P t y ∧ P.Monic ∧ DegreeLe_1 P (G^[3] g) ∧
      height_1 P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      SubmoduleLimitModel F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ SubmoduleLimitModel F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def period_table_coefficient_height_bound : Prop := iterate_and_jump_growth_laws → absolute_value_valuation_compatibility_5 → dedekind_extension_property → ∀ G : ℕ → ℕ, Num_100 G →
  chart_representation_and_extension_laws G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), IsCurveFunctionField F K → IntegralProjectiveFamily P t y → P.Monic → DegreeLe_1 P (G^[3] g) →
  height_1 P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : Med_100 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.sta_100 ≤ jump_1 G g ∧ (∀ l, 𝓑.d l ≤ jump_1 G g) ∧
      (∀ l, SubmoduleLimitModel F t y (jump_1 G g) (jump_1 G g * (1 + H)) (𝓑.ω l) ∧
        SubmoduleLimitModel F t y (jump_1 G g) (jump_1 G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ jump_1 G g * (1 + H)

def number_field_valuation_condition_165 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → P.Monic → DegreeLe_1 P g →
  height_1 P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def valuation_condition_over_number_fields_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  IsCurveFunctionField F K → IntegralProjectiveFamily P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def local_valuation_hypothesis : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  IntegralProjectiveFamily P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (valuation_transition D t r P.natDegree M f)

def finite_place_condition_24 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  IntegralProjectiveFamily P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * valuation_transition D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def valuation_transition_submodule_limit_model : Prop := ∀ G : ℕ → ℕ, Num_100 G → chart_representation_and_extension_laws G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), IntegralProjectiveFamily P t y → D t = 1 → DegreeLe_1 P g → height_1 P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      SubmoduleLimitModel F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (valuation_transition D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def valuation_comparison_condition_28 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), IsCurveFunctionField F K →
  IntegralProjectiveFamily P t y → P.Monic → DegreeLe_1 P g → height_1 P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ SubmoduleLimitModel F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ bounded_degree_values F t d ∧ SubmoduleLimitModel F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ bounded_degree_values F t d, x ∈ Submodule.span F (s : Set K)

def valuation_bound_condition_13 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), IsCurveFunctionField F K → IntegralProjectiveFamily P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ bounded_degree_values F t d) ∧
    ∀ x ∈ bounded_degree_values F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : Med_100 F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def global_valuation_condition_24 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : Med_100 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K → IntegralProjectiveFamily P 𝓑.t y →
  P.Monic → DegreeLe_1 P g → height_1 P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, SubmoduleLimitModel F 𝓑.t y g H b → SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, SubmoduleLimitModel F 𝓑.t y g H (𝓑.ω l)) → (∀ l, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def number_field_valuation_of_lift : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → number_field_valuation_condition_165 G'
def number_field_valuation_of_dedekind_extension : Prop := dedekind_extension_property → valuation_condition_over_number_fields_2
def valuation_approximation_property : Prop := valuation_condition_over_number_fields_2 → local_valuation_hypothesis
def finite_place_of_number_field_valuation : Prop := valuation_condition_over_number_fields_2 → finite_place_condition_24
def valuation_comparison_of_lift : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → valuation_comparison_condition_28 G'
def valuation_exponent_condition : Prop := absolute_value_valuation_compatibility_5 → valuation_bound_condition_13
def valuation_elimination_condition_1 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → global_valuation_condition_24 G'

def valuation_extension_condition_146 : Prop := number_field_valuation_of_lift → number_field_valuation_of_dedekind_extension →
  valuation_approximation_property → finite_place_of_number_field_valuation → valuation_transition_submodule_limit_model → valuation_comparison_of_lift → valuation_exponent_condition →
  valuation_elimination_condition_1 → period_table_coefficient_height_bound

def valuation_bound_condition_17 : Prop := exists_denominator_ne_zero_at_zero → period_table_coefficient_height_bound → theta_field_bound

end Corollaries_1.Curves_1
