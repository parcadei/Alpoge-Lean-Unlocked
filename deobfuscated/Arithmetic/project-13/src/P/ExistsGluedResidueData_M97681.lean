import P.Value_M43222

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def integral_family_condition {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def integral_approximation_condition {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, integral_family_condition b g ∧ house (x - g) ≤ ε
def integral_basis_bound (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def local_approximation_condition_3 (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def taylor_hom_subst {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def polynomial_congruence {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def integral_mv_polynomial_scale_bound {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def integral_polynomial_growth_condition {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure BoundedIntegralFrame {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  presentation_relation : BoundedIntegralLifts s Λ
  norm_embedding_le_mul_height_of_ne_zero : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ matrix_height_constant F + Real.log (independence_constant F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      integral_basis_bound (fun i => value_1 s (c i)) G ∧
    ∀ i, all_support_weights_le ℓ (c i) (2 * G)
end Defs

def derivation_condition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * inp_100 F * finrank ℚ F * degree_exponential_bound F ≤ g →
  ∃ (s : Fin (inp_100 F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (inp_100 F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    integral_basis_bound (fun i => value_1 s (c i)) ((2 * g) ^ inp_100 F * g) ∧
    ∀ i, all_support_weights_le (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ inp_100 F * g))
def local_approximation_of_integral_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  integral_basis_bound b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * matrix_height_constant F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, integral_family_condition b g → integral_approximation_condition b ((s : F) * g) ε → local_approximation_condition_3 g (Real.exp (7 * D)) ε D
def bounded_common_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * matrix_height_constant F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    local_approximation_condition_3 (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      integral_approximation_condition (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def polynomial_height_condition_53 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * inp_100 F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ degree_exponential_bound F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value_1 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ inp_100 F * (Real.exp A + 2)
def integral_frame_exp_coeff_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → integral_basis_bound b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      matrix_height_constant F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (inp_100 F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (inp_100 F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        value_1 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * inp_100 F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * inp_100 F * A) * (1 + house ((a * x : 𝓞 F) : F))
def number_field_specialization_condition : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def arithmetic_polynomial_condition_80 : Prop := derivation_condition_3 → local_approximation_of_integral_approximation → bounded_common_denominator → polynomial_height_condition_53 →
    integral_frame_exp_coeff_bounds →
  number_field_specialization_condition → exists_house_bounded_integral_lifts

def witt_constraint_polynomials {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def number_field_polynomial_height_condition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, integral_polynomial_growth_condition ℓ k P B → integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', integral_polynomial_growth_condition (r := r) ℓ k P B → integral_polynomial_growth_condition ℓ k' P' B' →
      integral_polynomial_growth_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, all_support_weights_le ℓ c B → ∃ P, integral_polynomial_growth_condition ℓ 1 P B ∧ aeval s P = value_1 s c
def bounded_integral_lifts_of_frame_change : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), BoundedIntegralLifts s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      BoundedIntegralLifts s' (10 * Λ + 5)
def integral_frame_specialization_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    BoundedIntegralFrame s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value_1 s c = x ∧ all_support_weights_le ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def arithmetic_polynomial_hypothesis_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  BoundedIntegralFrame s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      witt_constraint_polynomials s ∧
    ∀ j, integral_polynomial_growth_condition ℓ 2 (κ j) (Real.exp (8 * Λ))
def bounded_taylor_linear_coordinate_lift : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  BoundedIntegralFrame s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      integral_polynomial_growth_condition ℓ 4 P (Real.exp (40 * Λ))
def exists_taylor_substitution_congruent : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (value_1 s) → (∀ i, ∃ P,
      polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_congruence m (taylor_hom_subst s P) (C (δ ^ m ^ 3) * η)
def maximal_ideal_generators_of_mem_prime : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def arithmetic_polynomial_bound_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value_1 s) → M.IsMaximal →
      witt_constraint_polynomials s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ witt_constraint_polynomials s) ∧ ∃ t ∉ M, ∀ P ∈ witt_constraint_polynomials s,
      t * P ∈ Ideal.span (Set.range f)
def arithmetic_polynomial_reduction_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value_1 s) → (∀ i, ∃ P,
      polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, polynomial_congruence a (taylor_hom_subst s P) 0 → P ∈ witt_constraint_polynomials s ^ a
def bounded_taylor_congruent_replacement : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  1 ≤ B → ∀ P, polynomial_congruence a (taylor_hom_subst s P) 0 → integral_mv_polynomial_scale_bound ℓ (a + 1) (taylor_hom_subst s P) B →
    ∃ P', polynomial_congruence (a + 1) (taylor_hom_subst s P') (taylor_hom_subst s P) ∧
        integral_polynomial_growth_condition ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def arithmetic_polynomial_compatibility_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  0 ≤ B → ∀ η, integral_mv_polynomial_scale_bound ℓ m η B → ∃ P, integral_mv_polynomial_scale_bound ℓ m (η - taylor_hom_subst s P) (Real.exp (10 * m * Λ)) ∧
    integral_polynomial_growth_condition ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + inp_100 F)) * B + Real.exp (3 * m * Λ))
def arithmetic_polynomial_conclusion : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), BoundedIntegralFrame s ℓ Λ →
  0 ≤ B → ∀ P, integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) B → ∃ P', polynomial_congruence m (taylor_hom_subst s P') (taylor_hom_subst s P) ∧
    integral_polynomial_growth_condition ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + inp_100 F)) * B + Real.exp (200 * m ^ 3 * Λ))
def taylor_substitution_linear_congruence : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ degree_exponential_bound F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value_1 s) → (∀ i, ∃ P,
        polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_congruence 2 (taylor_hom_subst s P) (X i - C a * X i₁)

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

def witt_root_ceiling_bounds (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def weighted_polynomial_height {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def exponent_pair_condition_1 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def ArithmeticProductHypotheses {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  exponent_pair_condition_1 i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def pivot_coordinate_polynomial {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def mutual_substitution_inverse_mod_order {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, polynomial_congruence m (aeval Φ (aeval G η)) η ∧ polynomial_congruence m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure BoundedIntegralPolynomialData (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  truncated_coefficient_le : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  infinite_place_bounds : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  polynomial_degree_condition_85 : ∀ i, polynomial_congruence 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, polynomial_congruence m (taylor_hom_subst s P) (pivot_coordinate_polynomial i₁ a h i)
def BoundedIntegralPolynomialData.exists_glued_residue_data {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : BoundedIntegralPolynomialData s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (pivot_coordinate_polynomial i₁ N.a N.h i)
def is_etale_polynomial_presentation {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure RankedPolynomialChange (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, mutual_substitution_inverse_mod_order m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (witt_root_ceiling_bounds r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  frame_ne_succ_vanishing : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  finsupp_weight_bound : ∀ μ ∈ witt_root_ceiling_bounds r m, |wt μ| ≤ H
  shift : ∀ μ ∈ witt_root_ceiling_bounds r m, ∀ N : ℤ, ∃ P, P ∈ witt_constraint_polynomials s ∧ (aeval Φ (taylor_hom_subst s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ witt_root_ceiling_bounds r m, rank μ < rank ν → (aeval Φ (taylor_hom_subst s P)).coeff ν = 0) ∧
    integral_polynomial_growth_condition ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ witt_root_ceiling_bounds r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def nonempty_bounded_integral_polynomial_data_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      polynomial_congruence m (taylor_hom_subst s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_congruence 2 (taylor_hom_subst s P) (X i - C a * X i₁)) →
  degree_exponential_bound F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (BoundedIntegralPolynomialData s m i₁ i₂ β A)
def arithmetic_polynomial_descent : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, polynomial_congruence 2 (h i) 0) → ∃ Φ,
      mutual_substitution_inverse_mod_order m Φ (pivot_coordinate_polynomial i₁ a h)
def arithmetic_polynomial_uniformity : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedIntegralPolynomialData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, weighted_polynomial_height ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.exists_glued_residue_data '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def weighted_polynomial_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : BoundedIntegralPolynomialData s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, is_etale_polynomial_presentation m i₁ i₂ N.exists_glued_residue_data Γ ∧ weighted_polynomial_height ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ weighted_polynomial_height ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → weighted_polynomial_height ℓ (Γ i) ≤ 8 * Real.exp ℓ
def etale_inverse_coefficient_formula : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → mutual_substitution_inverse_mod_order m Φ G → is_etale_polynomial_presentation m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ exponent_pair_condition_1 i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def exists_prescribed_taylor_coeff : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : BoundedIntegralPolynomialData s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → mutual_substitution_inverse_mod_order m Φ (pivot_coordinate_polynomial i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, polynomial_congruence m (taylor_hom_subst s P) (C γ * η)) →
      degree_exponential_bound F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ witt_root_ceiling_bounds r m, ∀ M : ℤ, ∃ P, P ∈ witt_constraint_polynomials s ∧
    (aeval Φ (taylor_hom_subst s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ witt_root_ceiling_bounds r m, ν ≠ μ → ¬ ArithmeticProductHypotheses i₁ i₂ ν μ → (aeval Φ (taylor_hom_subst s P)).coeff ν = 0) ∧
    integral_mv_polynomial_scale_bound ℓ m (taylor_hom_subst s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def arithmetic_mv_polynomial_condition : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (witt_root_ceiling_bounds r m) ∧
    ∀ μ ∈ witt_root_ceiling_bounds r m, ∀ ν ∈ witt_root_ceiling_bounds r m, ArithmeticProductHypotheses i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ witt_root_ceiling_bounds r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (witt_root_ceiling_bounds r m).card ≤ (r + 1) ^ m ∧
  ((witt_root_ceiling_bounds r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def nonempty_ranked_polynomial_change : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), BoundedIntegralFrame s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (matrix_height_constant F) →
  (∀ i, ∃ P, polynomial_congruence 2 (taylor_hom_subst s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), polynomial_congruence 2 (taylor_hom_subst s P) (X i - C a * X i₁)) →
  Nonempty (RankedPolynomialChange s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + inp_100 F))
    (m ^ 5 * matrix_height_constant F + 40 * m ^ 4 * (r + inp_100 F) * (r + 1) ^ m))
def repeated_integral_tuple_data_nonempty : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (RankedPolynomialChange s m k' ℓ H E) →
  Nonempty (AdaptedUnimodularMatrix (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def bounded_integral_family_avoiding_small_integers : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * matrix_height_constant F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * inp_100 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    BoundedIntegralFrame s ℓ (2 * 10 ^ 6 * inp_100 F ^ 2 * (matrix_height_constant F + Real.log (K + 1)))

def polynomial_criterion_of_matrix_derivation_degree : Prop := exists_house_bounded_integral_lifts → derivation_condition_3 → bounded_integral_lifts_of_frame_change →
    bounded_integral_family_avoiding_small_integers
def arithmetic_polynomial_of_height_specialization : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → arithmetic_polynomial_hypothesis_1
def arithmetic_polynomial_lifting : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → bounded_taylor_linear_coordinate_lift
def arithmetic_polynomial_specialization : Prop := maximal_ideal_generators_of_mem_prime → arithmetic_polynomial_bound_28
def arithmetic_matrix_of_polynomial_conditions : Prop := arithmetic_polynomial_bound_28 → arithmetic_polynomial_reduction_2
def arithmetic_polynomial_approximation : Prop := number_field_polynomial_height_condition_5 → integral_frame_specialization_condition → arithmetic_polynomial_hypothesis_1 → bounded_taylor_linear_coordinate_lift →
    arithmetic_polynomial_reduction_2 → bounded_taylor_congruent_replacement
def arithmetic_polynomial_interpolation : Prop := number_field_polynomial_height_condition_5 → arithmetic_polynomial_compatibility_1
def polynomial_conclusion_of_elimination_compat : Prop := number_field_polynomial_height_condition_5 → bounded_taylor_congruent_replacement → arithmetic_polynomial_compatibility_1 → arithmetic_polynomial_conclusion
def polynomial_height_bound_of_uniformity : Prop := arithmetic_polynomial_uniformity → weighted_polynomial_height_bounds
def arithmetic_polynomial_separation : Prop := weighted_polynomial_height_bounds → etale_inverse_coefficient_formula → exists_prescribed_taylor_coeff
def polynomial_coefficient_condition_of_descent : Prop := exists_taylor_substitution_congruent → arithmetic_polynomial_conclusion → nonempty_bounded_integral_polynomial_data_1 → arithmetic_polynomial_descent →
    exists_prescribed_taylor_coeff → arithmetic_mv_polynomial_condition →
  nonempty_ranked_polynomial_change
def glued_residue_number_field_polynomial_hypothesis : Prop := bounded_integral_family_avoiding_small_integers → integral_frame_specialization_condition → bounded_taylor_linear_coordinate_lift →
    taylor_substitution_linear_congruence → nonempty_ranked_polynomial_change →
  repeated_integral_tuple_data_nonempty → arithmetic_matrix_condition_4

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

def exp_neg_log_discriminant_le_house : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  integral_family_condition (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-log_discriminant F) ≤ house x

def integral_family_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-log_discriminant F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ integral_family_condition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def integral_family_of_ideal_norm : Prop := exp_neg_log_discriminant_le_house → integral_family_condition_1

def ideal_height_condition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * degree_exponential_bound F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def bounded_integral_family_representatives : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), integral_basis_bound b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, integral_family_condition b t) ∧
    ∀ g, integral_family_condition b g → ∃ t ∈ T, integral_family_condition (id : 𝓞 F → 𝓞 F) (g - t)

def ideal_box_count_bound_by_norm : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def field_height_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, integral_family_condition b l → ∃ t ∈ T, integral_family_condition (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ integral_approximation_condition b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, integral_family_condition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def polynomial_condition_of_integral_family : Prop := ideal_height_condition_6 → bounded_integral_family_representatives → ideal_box_count_bound_by_norm →
  field_height_condition_2 → integral_family_condition_1 → local_approximation_of_integral_approximation

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1

def matrix_independence_condition_3 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def matrix_independence_condition_1 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def matrix_span_condition_2 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def matrix_independence_condition_4 : Prop := matrix_independence_condition_3 → matrix_independence_condition_1 → matrix_span_condition_2 →
  number_field_specialization_condition

end w_arith.AllDegreesForm_1

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

def number_field_polynomial_condition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), SmallIntegralBasis F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * independence_constant F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def number_field_polynomial_condition_55 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  polynomial_congruence 2 (taylor_hom_subst s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def polynomial_growth_bound_mono : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  integral_polynomial_growth_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, integral_polynomial_growth_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, integral_polynomial_growth_condition ℓ k P B → integral_polynomial_growth_condition ℓ k Q B' →
    integral_polynomial_growth_condition ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), integral_polynomial_growth_condition ℓ k P B →
    integral_polynomial_growth_condition ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → integral_polynomial_growth_condition ℓ k P B → integral_polynomial_growth_condition ℓ k' P B'

def weighted_polynomial_height_condition : Prop :=
  number_field_polynomial_condition_13 → number_field_polynomial_condition_55 → polynomial_growth_bound_mono → arithmetic_polynomial_lifting

end w_arith.AllDegreesForm_1

end
