module
public import P.Local_M27145
public import P.DifferentialExactness_M42899

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement_1

def coordinate_denominator (x : ℚ) : ℕ := max x.num.natAbs x.den

def curve_of_polynomial (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def point_x_coord {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def iterate_polynomial_step (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (iterate_polynomial_step φ i)

def int_polynomial_root_condition (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (iterate_polynomial_step φ k) ≠ (α : ℂ)

def paired_polynomial_radical_estimate : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        differential_exactness f a b ≠ 0 → differential_exactness g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (naturalRadical_1 (b * differential_exactness f a b * (b' * differential_exactness g a' b')).natAbs : ℝ)

def dedekind_curve_hypothesis_1 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((coordinate_denominator x : ℝ) * coordinate_denominator x') ^ ε

def dedekind_weierstrass_condition_4 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (curve_of_polynomial f).toAffine.Point) (Q : (curve_of_polynomial g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![point_x_coord (n • P), point_x_coord (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (point_x_coord (n • P)).den (point_x_coord (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def weierstrass_integrality_condition_15 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((coordinate_denominator x : ℝ) * coordinate_denominator u) ^ ε

def weierstrass_prime_condition_6 : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * naturalRadical_1 (x.num * x.den * (x'.num * x'.den)).natAbs * ((coordinate_denominator x : ℝ) * coordinate_denominator x') ^ ε

def weierstrass_local_bound_5 : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, int_polynomial_root_condition φ α → int_polynomial_root_condition ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((iterate_polynomial_step φ n).eval x₀ : ℤ) : ℚ), (((iterate_polynomial_step ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((iterate_polynomial_step φ n).eval x₀ - α) ((iterate_polynomial_step ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def weierstrass_global_bound : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              naturalRadical_1 (f.eval a * g.eval a').natAbs

def dedekind_weierstrass_condition_18 : Prop := parameter_fiber_height_condition → paired_polynomial_radical_estimate

def weierstrass_model_condition : Prop := parameter_fiber_height_condition → dedekind_curve_hypothesis_1

def weierstrass_local_condition_19 : Prop := parameter_fiber_height_condition → dedekind_weierstrass_condition_4

def weierstrass_global_condition_6 : Prop := parameter_fiber_height_condition → weierstrass_integrality_condition_15

def weierstrass_reduction_condition_3 : Prop := parameter_fiber_height_condition → weierstrass_prime_condition_6

def weierstrass_ideal_condition : Prop := parameter_fiber_height_condition → weierstrass_local_bound_5

def weierstrass_integrality_condition_14 : Prop := parameter_fiber_height_condition → weierstrass_global_bound

namespace IntegralWeierstrassModels_1

open is_local_equation_pair

section Defs

def indexed_weierstrass_polynomial (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (smooth_frame_polynomial (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (smooth_frame_polynomial (k := k) p.1) - X (smooth_frame_polynomial (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (shifted_coordinate_index (N := N) i) - X (smooth_frame_polynomial (k := k) a))

variable {L : Type} [Field L]

def update_coordinates {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def coordinate_family_height [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def extended_coordinate_condition {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = extended_coordinate_tuple E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.aev_100 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def curve_uniform_estimate : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), rational_ideal_condition P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (extended_coordinate_tuple E Y) (top_differential_form N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (extended_coordinate_tuple E Y) (indexed_weierstrass_polynomial N k S) ≠ 0

def weierstrass_reduction_condition_11 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), rational_ideal_condition P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), extended_coordinate_condition (indexed_weierstrass_polynomial N k S) P Q E Y I hM hn

def weierstrass_prime_condition_19 : Prop := dedekind_norm_condition_1 → curve_uniform_estimate → weierstrass_reduction_condition_11

def weierstrass_dedekind_condition_4 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), rational_ideal_condition P → extended_coordinate_condition (indexed_weierstrass_polynomial N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.chart_height_condition b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.chart_height_condition b q (Y i - E a)

def weierstrass_discriminant_condition_7 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), rational_ideal_condition P → extended_coordinate_condition F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.der_117 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def weierstrass_valuation_condition_10 : Prop := dedekind_height_condition → curve_uniform_estimate → weierstrass_discriminant_condition_7

def weierstrass_model_condition_9 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), rational_ideal_condition P → extended_coordinate_condition F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.CoordinateSubalgebra f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_point_condition P e →
            eval_nested_mv_polynomial G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.coordinate_mem_linear_filtration _⟩ = extended_coordinate_tuple e x i

def weierstrass_discriminant_condition_5 : Prop := dedekind_parameter_condition_3 → curve_uniform_estimate → weierstrass_model_condition_9

def weierstrass_prime_condition_8 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), rational_ideal_condition P → extended_coordinate_condition (indexed_weierstrass_polynomial N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.CoordinateSubalgebra f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.coordinate_mem_linear_filtration _⟩ = extended_coordinate_tuple e x i) →
        admissible_tuple e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.projective_height_1 (fun i => φ ⟨Q.x i, U.coordinate_mem_linear_filtration i⟩) ≤ coordinate_family_height S e x

def curve_error_condition (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), rational_ideal_condition P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), ideal_point_condition P e → admissible_tuple e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → eval_nested_mv_polynomial G e x ≠ 0 →
            ∑ i, family_height (update_coordinates (S i) e (x i)) ≤
              coordinate_family_height S e x + ε * family_height (extended_coordinate_tuple e x) + err d C (log |(discr L : ℝ)|)

def weierstrass_extension_condition_2 : Prop :=
  weierstrass_reduction_condition_11 → weierstrass_dedekind_condition_4 → weierstrass_discriminant_condition_7 → integral_parameter_log_height_le → weierstrass_prime_condition_8 →
    weierstrass_model_condition_9 →
      (chart_fiber_height_condition → curve_error_condition degree_scale_bound_1) ∧ (parameter_fiber_height_condition → curve_error_condition dedekind_error_bound)

def weierstrass_local_condition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ family_height (update_coordinates A e x)

def weierstrass_integrality_condition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, family_height (extended_coordinate_tuple e x) ≤ ∑ i, ht (x i) + C

def weierstrass_ideal_condition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), admissible_tuple e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, differential_exactness (F i) (a i) (b i) ≠ 0) →
          coordinate_family_height S e (fun i => (a i : L) / b i) ≤
            log (naturalRadical_1 (∏ i, b i * differential_exactness (F i) (a i) (b i)).natAbs) + C

def weierstrass_reduction_condition_22 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def adjoin_specialization_height_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (coordinate_denominator x : ℝ)

def weierstrass_discriminant_condition_3 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), admissible_tuple e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, differential_exactness (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = differential_exactness f a b ∧
        differential_exactness (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = differential_exactness g a b

def weierstrass_height_condition_25 : Prop :=
  curve_error_condition dedekind_error_bound → weierstrass_local_condition_2 → weierstrass_integrality_condition_13 → weierstrass_ideal_condition_2 →
    weierstrass_reduction_condition_22 → adjoin_specialization_height_bound → weierstrass_discriminant_condition_3 → paired_polynomial_radical_estimate

def radical_product_and_square_laws : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    naturalRadical_1 (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      naturalRadical_1 (u * v).natAbs ≤ naturalRadical_1 u.natAbs * naturalRadical_1 v.natAbs ∧
      naturalRadical_1 (u ^ 2).natAbs = naturalRadical_1 u.natAbs ∧ naturalRadical_1 u.natAbs ≤ u.natAbs

def weierstrass_uniform_bound_4 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      differential_exactness f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (coordinate_denominator x : ℝ) ^ 2

def weierstrass_arithmetic_condition_10 : Prop :=
  paired_polynomial_radical_estimate → radical_product_and_square_laws → weierstrass_uniform_bound_4 → dedekind_curve_hypothesis_1

def weierstrass_valuation_condition_11 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (curve_of_polynomial f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (coordinate_denominator (point_x_coord (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def weierstrass_finite_place_condition : Prop :=
  dedekind_curve_hypothesis_1 → weierstrass_valuation_condition_11 → dedekind_weierstrass_condition_4

def weierstrass_base_change_condition : Prop :=
  paired_polynomial_radical_estimate → radical_product_and_square_laws → weierstrass_uniform_bound_4 → weierstrass_integrality_condition_15

def weierstrass_invariant_condition_1 : Prop := paired_polynomial_radical_estimate → radical_product_and_square_laws → weierstrass_prime_condition_6

def weierstrass_local_bound_1 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, int_polynomial_root_condition φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((iterate_polynomial_step φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (iterate_polynomial_step φ i - Polynomial.C α).natDegree = d ^ i

def weierstrass_global_bound_2 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((iterate_polynomial_step φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def weierstrass_divisor_condition : Prop :=
  paired_polynomial_radical_estimate → radical_product_and_square_laws → weierstrass_local_bound_1 → weierstrass_global_bound_2 → weierstrass_local_bound_5

def weierstrass_uniformity_condition_1 : Prop := paired_polynomial_radical_estimate → radical_product_and_square_laws → weierstrass_global_bound

end IntegralWeierstrassModels_1

end Corollaries_1
