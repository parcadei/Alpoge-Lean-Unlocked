import P.Core_M94533

namespace w_arith.GoodReduction_1

open NumberField IsDedekindDomain Module Polynomial Real AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def log_residue_norm (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def degree_error_condition (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, EtaleSolution d ε A

def weierstrass_bound_2 (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def iterate_growth_bound (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + weierstrass_bound_2 D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def polynomial_size_bound_26 (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * weierstrass_bound_2 D * D) + m * D ^ 2 * (D + 2 + 2 * D * weierstrass_bound_2 D)

def two_pow_scaled_polynomial_size_bound (m n d A : ℕ) : ℕ := 2 ^ n * (n * polynomial_size_bound_26 m n (m * n.factorial * d) A + 1)

def local_polynomial_condition_5 (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def small_range_specialization (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def local_polynomial_order_condition (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((small_range_specialization m f t c).coeff i) ≤ 1) ∧
    v.valuation F (small_range_specialization m f t c).discr = 1

def has_integral_model_with_unit_discriminant (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def weierstrass_local_condition_9 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  degree_error_condition (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, local_polynomial_condition_5 n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    iterate_growth_bound F (n ^ 4 * finrank ℚ F) ε A (log_residue_norm S)

def ternary_bound_condition (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, local_polynomial_order_condition m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((small_range_specialization m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + log_residue_norm S + log |(discr F : ℝ)|)

def unary_bound_condition (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, has_integral_model_with_unit_discriminant W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + log_residue_norm S + log |(discr F : ℝ)|)

def weierstrass_global_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (degree_error_condition (6 * finrank ℚ F) ε A → (∀ v ∉ S, has_integral_model_with_unit_discriminant W v) →
    ht W.j ≤ 6 * iterate_growth_bound F (6 * finrank ℚ F) ε A (log_residue_norm S + log 2) + 10) ∧
  (degree_error_condition (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (log_residue_norm S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def integer_ring_condition : Prop := weierstrass_local_condition_9 ∧ weierstrass_global_condition ∧
  (∀ ε A, ternary_bound_condition (two_pow_scaled_polynomial_size_bound · · · A) (degree_error_condition · ε A) ∧
    unary_bound_condition (2 * two_pow_scaled_polynomial_size_bound 2 3 · A) (degree_error_condition · ε A)) ∧
  (exists_computable_etale_solution_bound → ∃ B : ℕ → ℕ, Computable B ∧ ternary_bound_condition (fun m n d => B (m + n + d)) (fun _ => True) ∧
    unary_bound_condition B fun _ => True)

end w_arith.GoodReduction_1
