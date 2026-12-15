import P.Value_M43222

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def integral_family_condition {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def integral_approximation_condition {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, integral_family_condition b g ∧ house (x - g) ≤ ε
def integral_basis_bound (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def local_approximation_condition_3 (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def taylor_hom_subst {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def polynomial_congruence {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def integral_mv_polynomial_scale_bound {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def integral_polynomial_growth_condition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure BoundedIntegralFrame {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  presentation_relation : BoundedIntegralLifts s Λ
  norm_embedding_le_mul_height_of_ne_zero : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ matrix_height_constant F + Real.log (independence_constant F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ integral_basis_bound (fun i => value_1 s (c i)) G ∧
    ∀ i, all_support_weights_le ℓ (c i) (2 * G)
end Defs

def derivation_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * inp_100 F * finrank ℚ F * degree_exponential_bound F ≤ g →
  ∃ (s : Fin (inp_100 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (inp_100 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    integral_basis_bound (fun i => value_1 s (c i)) ((2 * g) ^ inp_100 F * g) ∧
    ∀ i, all_support_weights_le (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ inp_100 F * g))
def local_approximation_of_integral_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  integral_basis_bound b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * matrix_height_constant F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, integral_family_condition b g → integral_approximation_condition b ((s : F) * g) ε → local_approximation_condition_3 g (Real.exp (7 * D)) ε D
def bounded_common_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * matrix_height_constant F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    local_approximation_condition_3 (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, integral_approximation_condition (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def polynomial_height_condition_53 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * inp_100 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ degree_exponential_bound F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value_1 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ inp_100 F * (Real.exp A + 2)
def integral_frame_exp_coeff_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → integral_basis_bound b G → a ≠ 0 → house (a : F) ≤ Real.exp A → matrix_height_constant F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (inp_100 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (inp_100 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, value_1 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * inp_100 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * inp_100 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def number_field_specialization_condition : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def arithmetic_polynomial_condition_80 : Prop := derivation_condition_3 → local_approximation_of_integral_approximation → bounded_common_denominator → polynomial_height_condition_53 → integral_frame_exp_coeff_bounds →
  number_field_specialization_condition → exists_house_bounded_integral_lifts

def witt_constraint_polynomials {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def number_field_polynomial_height_condition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, integral_polynomial_growth_condition ℓ k P B → integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', integral_polynomial_growth_condition (r := r) ℓ k P B → integral_polynomial_growth_condition ℓ k' P' B' → integral_polynomial_growth_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, all_support_weights_le ℓ c B → ∃ P, integral_polynomial_growth_condition ℓ 1 P B ∧ aeval s P = value_1 s c
def bounded_integral_lifts_of_frame_change : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), BoundedIntegralLifts s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → BoundedIntegralLifts s' (10 * Λ + 5)
def integral_frame_specialization_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), BoundedIntegralFrame s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value_1 s c = x ∧ all_support_weights_le ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def arithmetic_polynomial_hypothesis_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  BoundedIntegralFrame s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = witt_constraint_polynomials s ∧
    ∀ j, integral_polynomial_growth_condition ℓ 2 (κ j) (Real.exp (8 * Λ))
def bounded_taylor_linear_coordinate_lift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  BoundedIntegralFrame s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ integral_polynomial_growth_condition ℓ 4 P (Real.exp (40 * Λ))
def exists_taylor_substitution_congruent : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (value_1 s) → (∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_congruence m (taylor_hom_subst s P) (C (δ ^ m ^ 3) * η)
def maximal_ideal_generators_of_mem_prime : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def arithmetic_polynomial_bound_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value_1 s) → M.IsMaximal → witt_constraint_polynomials s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ witt_constraint_polynomials s) ∧ ∃ t ∉ M, ∀ P ∈ witt_constraint_polynomials s, t * P ∈ Ideal.span (Set.range f)
def arithmetic_polynomial_reduction_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value_1 s) → (∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, polynomial_congruence a (taylor_hom_subst s P) 0 → P ∈ witt_constraint_polynomials s ^ a
def bounded_taylor_congruent_replacement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  1 ≤ B → ∀ P, polynomial_congruence a (taylor_hom_subst s P) 0 → integral_mv_polynomial_scale_bound ℓ (a + 1) (taylor_hom_subst s P) B →
    ∃ P', polynomial_congruence (a + 1) (taylor_hom_subst s P') (taylor_hom_subst s P) ∧ integral_polynomial_growth_condition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def arithmetic_polynomial_compatibility_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  0 ≤ B → ∀ η, integral_mv_polynomial_scale_bound ℓ m η B → ∃ P, integral_mv_polynomial_scale_bound ℓ m (η - taylor_hom_subst s P) (Real.exp (10 * m * Λ)) ∧
    integral_polynomial_growth_condition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + inp_100 F)) * B + Real.exp (3 * m * Λ))
def arithmetic_polynomial_conclusion : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  0 ≤ B → ∀ P, integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) B → ∃ P', polynomial_congruence m (taylor_hom_subst s P') (taylor_hom_subst s P) ∧
    integral_polynomial_growth_condition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + inp_100 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def taylor_substitution_linear_congruence : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ degree_exponential_bound F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value_1 s) → (∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_congruence 2 (taylor_hom_subst s P) (X i - C a * X i₁)

end w_arith.AllDegreesForm_1
