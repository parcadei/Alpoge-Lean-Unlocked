module
public import P.EtaleSolution_M71087

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

def eval_bivariate {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def polynomial_extension_index {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def integral_weierstrass_log_height_bound : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def binary_form_solution_log_bound_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → eval_bivariate n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def primitive_binary_form_solution_log_bound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      eval_bivariate n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def schinzel_tijdeman_bound : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def integral_cubic_point_bound_of_uniform : Prop := Uniform_1 → integral_weierstrass_log_height_bound

def dedekind_height_of_uniformity : Prop := Uniform_1 → binary_form_solution_log_bound_1

def binary_form_solution_bound_of_uniform : Prop := Uniform_1 → primitive_binary_form_solution_log_bound

def polynomial_perfect_power_exponent_of_uniform : Prop := Uniform_1 → schinzel_tijdeman_bound

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def finite_prime_weight (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def is_integral_outside (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def integral_outside_places (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def height_one_prime_support_condition (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def local_triple_condition (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def polynomial_height (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def s_unit_equation_height_bound (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      integral_outside_places S u → integral_outside_places S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def linear_equation_height_bound_by_degree : Prop := ∀ d, ∃ c, s_unit_equation_height_bound d c

def prime_ideal_norm_condition : Prop := epsilon_bound_condition 1 → linear_equation_height_bound_by_degree

def local_dedekind_degree_growth_condition (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      is_integral_outside S x → is_integral_outside S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + polynomial_height f + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def Superelliptic_1 : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, local_dedekind_degree_growth_condition d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, local_dedekind_degree_growth_condition d k {2} c)

def superelliptic_of_uniform : Prop := Uniform_1 → Superelliptic_1

def degree_height_estimate (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → integral_outside_places S w → z ≠ 0 →
      is_integral_outside S x → is_integral_outside S z → eval_bivariate n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (finite_prime_weight S + ht μ) +
        c * (1 + polynomial_height f + Real.log |(discr F : ℝ)|)

def dedekind_local_condition_9 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, degree_height_estimate d n ε c

def binary_form_height_bound_implication : Prop := Uniform_1 → dedekind_local_condition_9

def generalized_fermat_ratio_height_bound (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      is_integral_outside S x → is_integral_outside S y → is_integral_outside S z → local_triple_condition S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def number_field_triple_condition : Prop := ∀ d, ∃ K, generalized_fermat_ratio_height_bound d K

def number_field_ramification_bound : Prop := epsilon_bound_condition (1 / 50) → number_field_triple_condition

def dedekind_extension_condition_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → height_one_prime_support_condition S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * finite_prime_weight S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def log_discr_bound_of_primitive_element : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def degree_bound_of_etale_solution : Prop := ∀ (d : ℕ) (A : ℝ), EtaleSolution d 1 A → s_unit_equation_height_bound d (|A| + 5)

def number_field_degree_estimate_1 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      is_integral_outside S x → is_integral_outside S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def uniform_height_bound_2 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      is_integral_outside S α₁ → is_integral_outside S α₂ → is_integral_outside S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def three_square_shifts_height_reduction : Prop := linear_equation_height_bound_by_degree → ∀ d, ∃ c, uniform_height_bound_2 d c

def number_field_uniformity_condition_2 : Prop :=
  dedekind_extension_condition_81 → log_discr_bound_of_primitive_element → (∀ d, ∃ c, uniform_height_bound_2 d c) → ∀ d, ∃ c, number_field_degree_estimate_1 d c

def square_value_height_bound_of_degree_estimates : Prop :=
  dedekind_extension_condition_81 → log_discr_bound_of_primitive_element → (∀ d, ∃ c, number_field_degree_estimate_1 d c) →
    ∀ d k, 3 ≤ k → ∃ c, local_dedekind_degree_growth_condition d k {2} c

def uniform_degree_estimate (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → is_integral_outside S x → x ≠ e₁ → x ≠ e₂ →
      height_one_prime_support_condition S m (x - e₁) → height_one_prime_support_condition S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + finite_prime_weight S)

def arithmetic_height_hypothesis_2 : Prop := ∀ (d : ℕ) (A : ℝ), EtaleSolution d (1 / 4) A → uniform_degree_estimate d (20 * |A| + 100)

def superelliptic_height_reduction : Prop :=
  log_discr_bound_of_primitive_element → (∀ d, ∃ c, uniform_degree_estimate d c) →
    ∀ d k, 2 ≤ k → ∃ c, local_dedekind_degree_growth_condition d k {m | 3 ≤ m} c

def binary_form_reduction_of_discriminant_bound : Prop := log_discr_bound_of_primitive_element → binary_form_height_bound_implication

def power_equation_height_bound_of_etale_solution : Prop := ∀ (d : ℕ) (A : ℝ), EtaleSolution d (1 / 50) A → generalized_fermat_ratio_height_bound d (1000 * |A| + 5000)

def integral_cubic_bound_of_square_value_bound : Prop := (∃ c, local_dedekind_degree_growth_condition 1 3 {2} c) → integral_weierstrass_log_height_bound

def dedekind_divisibility_condition_1 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, degree_height_estimate 1 n 1 c) → binary_form_solution_log_bound_1

def binary_form_bound_of_degree_height_estimates : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, degree_height_estimate 1 n 1 c) → primitive_binary_form_solution_log_bound

def dedekind_arithmetic_conclusion : Prop := log_discr_bound_of_primitive_element → (∀ d, ∃ c, uniform_degree_estimate d c) → schinzel_tijdeman_bound

theorem dedekind_condition_of_local_hypotheses (h : degree_bound_of_etale_solution) : prime_ideal_norm_condition := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem number_field_condition_of_dedekind_1 (h1 : dedekind_extension_condition_81) (h2 : log_discr_bound_of_primitive_element) (h3 : degree_bound_of_etale_solution)
    (h3a : three_square_shifts_height_reduction) (h4 : number_field_uniformity_condition_2) (h5 : square_value_height_bound_of_degree_estimates)
    (abv_100 : arithmetic_height_hypothesis_2) (h7 : superelliptic_height_reduction) : superelliptic_of_uniform := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, abv_100 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (dedekind_condition_of_local_hypotheses h3 (hU 1 one_pos))))⟩

theorem dedekind_field_of_local_conditions (h1 : dedekind_extension_condition_81) (h2 : log_discr_bound_of_primitive_element) (h3 : degree_bound_of_etale_solution)
    (h3a : three_square_shifts_height_reduction) (h4 : number_field_uniformity_condition_2) (h5 : square_value_height_bound_of_degree_estimates)
    (abv_100 : arithmetic_height_hypothesis_2) (h7 : superelliptic_height_reduction) (h_loc_9582 : integral_cubic_bound_of_square_value_bound) :
    integral_cubic_point_bound_of_uniform := fun hU =>
  h_loc_9582 ((number_field_condition_of_dedekind_1 h1 h2 h3 h3a h4 h5 abv_100 h7 hU).2 1 3 le_rfl)

theorem dedekind_arithmetic_of_intermediate_field (h2 : log_discr_bound_of_primitive_element) (h : binary_form_reduction_of_discriminant_bound) :
    binary_form_height_bound_implication := h h2

theorem dedekind_number_field_of_arithmetic (h2 : log_discr_bound_of_primitive_element) (h : binary_form_reduction_of_discriminant_bound) (hd : dedekind_divisibility_condition_1) :
    dedekind_height_of_uniformity := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem dedekind_field_of_auxiliary_conditions (h2 : log_discr_bound_of_primitive_element) (h : binary_form_reduction_of_discriminant_bound)
    (hd : binary_form_bound_of_degree_height_estimates) : binary_form_solution_bound_of_uniform := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem dedekind_arithmetic_of_field_conditions (h2 : log_discr_bound_of_primitive_element) (abv_100 : arithmetic_height_hypothesis_2)
    (hd : dedekind_arithmetic_conclusion) : polynomial_perfect_power_exponent_of_uniform := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, abv_100 d A hA⟩)

theorem dedekind_condition_of_stronger (h : power_equation_height_bound_of_etale_solution) : number_field_ramification_bound := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end Corollaries_1
