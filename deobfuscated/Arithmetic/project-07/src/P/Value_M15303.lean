module
public import P.ArithmeticGrowthOfAuxiliaryBounds_M59023
public import P.NatFunctionGrowthCondition_M78596
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField w_arith.V.EffectiveForm_1 w_arith.quadratic_field_conjugate_height_bound
  w_arith.IntegralWeierstrassModels_2 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1 Corollaries_1.IntegralWeierstrassModels

def is_integral_solution {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def nat_sequence_growth_condition (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ is_integral_solution I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def Sized_1 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def polynomial_system_at_point {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def complex_realization_condition {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), polynomial_system_at_point I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def integral_system_for_rational_zeros : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', Sized_1 n h f) ∧ complex_realization_condition I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → polynomial_system_at_point I' x

variable (G : ℕ → ℕ)

def polynomial_abs_bound : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, Sized_1 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, Sized_1 g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', Sized_1 (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, polynomial_system_at_point I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          polynomial_system_at_point I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → polynomial_system_at_point I' u → ∃ t, polynomial_system_at_point I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def bounded_polynomial_relation_over_extension (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def bombieri_lang_growth_condition : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, Sized_1 g h f) → (∃ u : σ → AlgebraicClosure ℚ, polynomial_system_at_point I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), bounded_polynomial_relation_over_extension (G g) (G g * (1 + h)) F ∧ polynomial_system_at_point I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def integer_family_bound (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def integral_pair_condition (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def number_ring_prime_ideal_condition : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → DegreeLe_1 P n →
  integral_pair_condition P J T → integer_family_bound G n J T

def dedekind_local_bound : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, Sized_1 n h f) → complex_realization_condition I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ polynomial_system_at_point I x) →
    integer_family_bound G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def represents_fraction (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def value_1 (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def admissible_lattice_points (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  represents_fraction S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (value_1 A B z - α) * (value_1 A B z - β) * r.eval (value_1 A B z) = p.eval (value_1 A B z)

def rational_pair_condition (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  represents_fraction S d n A B ∧ represents_fraction S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ value_1 A' B z ^ 2 = ∏ a, (value_1 A B z - e a)
end Data

def rat_bivariate_degree_condition (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def laurent_coefficient_condition (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def etale_chart_series_condition (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def has_ideal_factorization_1 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  IntegralProjectiveFamily P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, etale_chart_series_condition ι x y x₀ y₀

def dedekind_extension_condition_12 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → IntegralProjectiveFamily P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K → etale_chart_series_condition ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + prime_matrix_condition_of_siegel_geometry ℚ K ∧
      ∀ f ∈ V, laurent_coefficient_condition ι j f

def field_algebra_condition_11 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), IsCurveFunctionField ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, laurent_coefficient_condition ι j f) →
    (∃ s, laurent_coefficient_condition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), laurent_coefficient_condition ι 2 u ∧ laurent_coefficient_condition ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def bounded_rational_representation : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  IntegralProjectiveFamily P x y → IsCurveFunctionField ℚ K → DegreeLe_1 P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      represents_fraction (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def laurent_embedding_condition (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → IntegralProjectiveFamily P x y → IsCurveFunctionField ℚ K → DegreeLe_1 P n → etale_chart_series_condition ι x y x₀ y₀ →
      integral_pair_condition P J T → Q K ι → rat_bivariate_degree_condition P ((n + 2) ^ 4) ∨
        admissible_lattice_points (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          rational_pair_condition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def field_extension_property_1 : Prop := bounded_rational_representation → laurent_embedding_condition fun _ _ _ ι => ∃ s, laurent_coefficient_condition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def fractional_ideal_condition : Prop := bounded_rational_representation → laurent_embedding_condition fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), laurent_coefficient_condition ι 2 u ∧
  laurent_coefficient_condition ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def binary_lattice_criterion (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      bounded_polynomial_relation_over_extension (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def integer_family_bound_of_monic_polynomial : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  DegreeLe_1 P n → integral_pair_condition P J T → rat_bivariate_degree_condition P n → integer_family_bound G n J T

def dedekind_uniform_bound_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe_1 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def tuple_prime_support {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, finite_place_order v (z j) ≠ 0}

def exceptional_place_estimate : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → bounded_polynomial_relation_over_extension n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → field_tuple_condition ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    specialized_monomial_linear_map ρ x₀ ≠ 0 → (∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - integral_family_over_fraction_field ρ a)) → G g < X.card → ∃ x ∈ X, tuple_local_size ρ x - log θ ≤
        prime_power_weight_bound (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀ ∪ tuple_prime_support z)) + (n + 4) ^ 3 * J / g + G g

def CoreHypotheses : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def tuple_card_bound_of_prime_support : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → bounded_polynomial_relation_over_extension n J L → 1 ≤ J → field_tuple_condition ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, specialized_monomial_linear_map ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      prime_power_weight_bound (exceptional_prime_set_1 ρ x \ (coordinate_prime_support ρ ∪ exceptional_prime_set_1 ρ x₀ ∪ tuple_prime_support z)) ≤ tuple_local_size ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def exponent_pair_criterion (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → DegreeLe_1 P n → integral_pair_condition P J T → bounded_polynomial_relation_over_extension n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure ModelLiftingPrinciples : Prop where
  thin : integral_system_for_rational_zeros
  effective_form_of_lift : ∀ G G', Lift G G' → polynomial_abs_bound G'
  absolute_value_bound_of_theta_locus : ∀ G G', theta_locus_at 1 G G' → field_growth_function_condition G → polynomial_abs_bound G → bombieri_lang_growth_condition G'
  branch : has_ideal_factorization_1
  evaluation_at_injective_places : absolute_value_valuation_compatibility_5 → sharp_uniform_mordell_condition → dedekind_extension_condition_12
  rational_or_cubic_laurent_presentation : field_algebra_condition_11
  fraction : absolute_value_valuation_compatibility_5 → bounded_rational_representation
  base_field_condition : field_extension_property_1
  intermediate_valuation_data : fractional_ideal_condition
  lift_polynomial_bound : ∀ G G', Lift G G' → bombieri_lang_growth_condition G → binary_lattice_criterion G' admissible_lattice_points
  effective_lift_polynomial_bound : ∀ G G', Lift G G' → bombieri_lang_growth_condition G → binary_lattice_criterion G' rational_pair_condition
  polynomial : ∀ G G', Lift G G' → bombieri_lang_growth_condition G → integer_family_bound_of_monic_polynomial G'
  common : dedekind_uniform_bound_2
  cell : log_height_eq_sum_selected_place_logs → ∀ G, degree_bound_condition_1 G → exceptional_place_estimate G
  cells : CoreHypotheses
  lineCount : CoreHypotheses → ∀ G G', Lift G G' → field_growth_function_condition G → exceptional_place_estimate G → tuple_card_bound_of_prime_support G'
  absolute_value_index : dedekind_uniform_bound_2 → ∀ G G', Lift G G' → tuple_card_bound_of_prime_support G → exponent_pair_criterion G' admissible_lattice_points
  polynomial_bound_of_lift_1 : dedekind_uniform_bound_2 → exceptional_prime_weight_bound_of_power_ratio → ∀ G G', Lift G G' → tuple_card_bound_of_prime_support G → exponent_pair_criterion G' rational_pair_condition
  energy_gap_le_perturbed_norm_sq : has_ideal_factorization_1 → dedekind_extension_condition_12 → field_algebra_condition_11 → bounded_rational_representation → field_extension_property_1 → fractional_ideal_condition → dedekind_uniform_bound_2 →
    ∀ G G', Lift G G' → nat_function_growth_condition_2 G → binary_lattice_criterion G admissible_lattice_points → binary_lattice_criterion G rational_pair_condition → integer_family_bound_of_monic_polynomial G →
      exponent_pair_criterion G admissible_lattice_points → exponent_pair_criterion G rational_pair_condition → number_ring_prime_ideal_condition G'
  space : ∀ G G', theta_locus_at 1 G G' → polynomial_abs_bound G → number_ring_prime_ideal_condition G → dedekind_local_bound G'
  top : integral_system_for_rational_zeros → ∀ G G', Lift G G' → dedekind_local_bound G → nat_sequence_growth_condition G'

theorem ModelLiftingPrinciples.stable_lift_of_fibre_and_high (s : ModelLiftingPrinciples) (reduced : absolute_value_valuation_compatibility_5) (local_section_differential : sharp_uniform_mordell_condition) (exists_derivation_value_of_ne_zero : log_height_eq_sum_selected_place_logs)
    (meet : exceptional_prime_weight_bound_of_power_ratio) (facts : bound_of_lift) {G : ℕ → ℕ} (h : Num_100 G) (fibre : StableLiftFamily G degree_bound_condition_1)
    (high : StableLiftFamily G nat_function_growth_condition_2) : StableLiftFamily (jump_1^[6] G) nat_sequence_growth_condition := by
  have up : ∀ i {G'}, (∀ b, jump_1^[i + 1] G b ≤ G' b) → theta_locus_at 1 (jump_1^[i] G) G' := fun i _ hG =>
    ⟨h.prime_power_window_iterate_jump_1 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump_1]; exact hG b⟩
  have le : ∀ i j b, jump_1^[i] G b ≤ jump_1^[i + j] G b := h.iterate_jump_le_add
  have f₁ : StableLiftFamily (jump_1^[1] G) field_growth_function_condition := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : StableLiftFamily (jump_1^[1] G) polynomial_abs_bound := fun _ hG => s.effective_form_of_lift _ _ (up 0 hG).lift
  have z₂ : bombieri_lang_growth_condition (jump_1^[2] G) := s.absolute_value_bound_of_theta_locus _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : tuple_card_bound_of_prime_support (jump_1^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell exists_derivation_value_of_ne_zero _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : number_ring_prime_ideal_condition (jump_1^[4] G) := s.energy_gap_le_perturbed_norm_sq s.branch (s.evaluation_at_injective_places reduced local_section_differential) s.rational_or_cubic_laurent_presentation (s.fraction reduced)
    s.base_field_condition s.intermediate_valuation_data s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.lift_polynomial_bound _ _ u₃ z₂)
    (s.effective_lift_polynomial_bound _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.absolute_value_index s.common _ _ u₃ l₂)
    (s.polynomial_bound_of_lift_1 s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end Corollaries_1.PolynomialAdjoin
