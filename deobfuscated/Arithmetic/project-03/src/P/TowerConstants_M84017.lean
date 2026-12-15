module
public import P.ExistsAlgClosedValuationExtension_M83298
public import P.AbsoluteValueExtensionPoint_M73884
public import P.EvalWeightedHomogeneousScale_M41776

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.Moc_101
open NumberField Module AbcStatement_1 Filter Matrix Height

def exists_integral_embedding_over_ultrafilter : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (h_arg_2351 : NumberFieldLimitModel U J fun _ => ℚ) (𝔸 : NumberFieldLimitModel U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : h_arg_2351.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (h_arg_2351.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial h_arg_2351.L, g.Monic ∧ g.eval₂ j x = 0

structure UltrafilterFrameScale (P : Pair) (𝒰 : has_negligible_height.Fra_100 P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : NumberFieldLimitModel U J F
  ι : P.K →+* 𝔸.L
  fil_101 : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    adelic_height (fun β => 𝔸.val i (ι (P.der_117 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] UltrafilterFrameScale.field UltrafilterFrameScale.numberField

def absolute_value_duality : Prop := ∀ (P : Pair) (𝒰 : has_negligible_height.Fra_100 P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (UltrafilterFrameScale P 𝒰 d ε)

structure Tow_100 (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  is_algebraic_of_is_integral_adjoin : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def linear_constraint_condition {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def weighted_moment_condition {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, linear_constraint_condition ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    linear_constraint_condition ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def log_derivative_weighted_moments : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : Tow_100 K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      weighted_moment_condition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def specialized_height_estimate : Prop := ∀ (P : Pair) (𝒰 : has_negligible_height.Fra_100 P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : Tow_100 K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', adelic_height (fun β => z.val (ι (P.der_117 (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          adelic_height (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def rational_prime_weight_bound {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def number_field_polynomial_log_condition : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (X : MonicPolynomialSystem 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, rational_prime_weight_bound (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.derivation_eval_quotient X.D f) a)

def tower_local_absolute_value_condition : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def det_rank_one_update_bound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def abs_sum_le_card_factor_mul : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → rational_prime_weight_bound E Λ f m →
    (∀ β k, weighted_moment_condition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, adelic_height j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def number_field_polynomial_log_estimate : Prop := ∀ (𝒮 : SmoothHomogeneousPresentation) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : MonicPolynomialSystem 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : Tow_100 X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def exists_integral_field_embedding_1 : Prop := directional_derivative_nonneg_criterion.UniformBoxBounds → directional_derivative_nonneg_criterion.ded_100 → exists_integral_embedding_over_ultrafilter
def satisfies_triangle_inequality : Prop := bombieri_lang_height_hypothesis.weighted_valuation_extension_condition → log_derivative_weighted_moments
def num_104 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → directional_derivative_nonneg_criterion.number_field_extension_condition_13 → InjectiveCommutingContraction →
  has_negligible_height.weighted_eval_absolute_value_condition → specialized_height_estimate
def number_field_polynomial_condition_of_contraction : Prop :=
  directional_derivative_nonneg_criterion.ded_100 → FieldExtensionData.absolute_value_valuation_condition_1 → is_surjective_mod_prime.arithmetic_polynomial_condition → admissible_degree_predicate → number_field_polynomial_log_condition
def absolute_value_growth_of_local_condition : Prop := tower_local_absolute_value_condition → det_rank_one_update_bound → abs_sum_le_card_factor_mul
def polynomial_evaluation_condition_6 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → chart_number_field_extension_condition → number_field_polynomial_log_estimate
def is_empty_exceptional_family : Prop := subfield_degree_condition → directional_derivative_nonneg_criterion.ded_100 → directional_derivative_nonneg_criterion.intermediate_field_condition_76 → exists_integral_embedding_over_ultrafilter → number_field_polynomial_log_estimate →
  specialized_height_estimate → log_derivative_weighted_moments → number_field_polynomial_log_condition → abs_sum_le_card_factor_mul → absolute_value_duality
def number_field_valuation_comparison_2 : Prop := subfield_degree_condition → directional_derivative_nonneg_criterion.ded_100 → has_negligible_height.adjoin_specialization_height_bound → has_negligible_height.log_height_coord_le_of_first_eq_one →
  has_negligible_height.height_approximation_condition_1 → absolute_value_duality → ∀ d, admissible_error_bound {d} fun C L => L + C

theorem number_field_comparison_of_duality (dual : number_field_arithmetic_condition_7) (ext : FieldExtensionData.absolute_value_valuation_condition_1) (contraction : InjectiveCommutingContraction)
    (exists_curve_derivation_bound : absolute_height_condition_4) (base_scheme : subfield_degree_condition) (analytic_family_specialization_1 : chart_number_field_extension_condition) (free : admissible_degree_predicate)
    (eventually_uniform_galois_estimate : directional_derivative_nonneg_criterion.UniformBoxBounds) (values : directional_derivative_nonneg_criterion.ded_100) (points : directional_derivative_nonneg_criterion.intermediate_field_condition_76)
    (constants : directional_derivative_nonneg_criterion.number_field_extension_condition_13) (adjoin : is_surjective_mod_prime.arithmetic_polynomial_condition) (bound : bombieri_lang_height_hypothesis.weighted_valuation_extension_condition)
    (compare : has_negligible_height.weighted_eval_absolute_value_condition) (exists_bounded_rational_representation : has_negligible_height.adjoin_specialization_height_bound) (coordinate : has_negligible_height.log_height_coord_le_of_first_eq_one)
    (le : has_negligible_height.height_approximation_condition_1) (exists_finsupp_finite_place_exponents : tower_local_absolute_value_condition) (rankOne : det_rank_one_update_bound) (is_algebraic_of_is_integral_adjoin : exists_integral_field_embedding_1)
    (expansion : satisfies_triangle_inequality) (number_field_extension_data : num_104) (pole : number_field_polynomial_condition_of_contraction) (sum : absolute_value_growth_of_local_condition)
    (tower_1 : polynomial_evaluation_condition_6) (contradiction : is_empty_exceptional_family) (frames : number_field_valuation_comparison_2) : chart_fiber_height_condition :=
  exists_curve_derivation_bound (frames base_scheme values exists_bounded_rational_representation coordinate le
    (contradiction base_scheme values points (is_algebraic_of_is_integral_adjoin eventually_uniform_galois_estimate values) (tower_1 dual ext analytic_family_specialization_1)
      (number_field_extension_data dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum exists_finsupp_finite_place_exponents rankOne)))

end w_arith.V.weighted_order_bound.Moc_101
