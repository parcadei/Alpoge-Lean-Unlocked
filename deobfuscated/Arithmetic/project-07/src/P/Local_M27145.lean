module
public import P.ExistsChartForParameterFiber_M91011
public import P.IntegralZeroSetBounds_M82356

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement_1

def polynomial_solution_set {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def dedekind_extension_condition_6 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (polynomial_solution_set 2 f).encard ≤ B

def dedekind_pair_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (polynomial_solution_set 2 f).encard ≤ B

def number_field_basis_condition : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (polynomial_solution_set m f).encard ≤ B

def dedekind_residue_condition : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def number_field_lattice_condition_1 : Prop := chart_fiber_height_condition → dedekind_extension_condition_6

def number_field_approximation_condition : Prop := parameter_fiber_height_condition → dedekind_pair_condition

def dedekind_comparison_condition : Prop := chart_fiber_height_condition → number_field_basis_condition

def dedekind_reduction_condition_1 : Prop := chart_fiber_height_condition → dedekind_residue_condition

namespace is_local_equation_pair

section Defs

variable {L : Type} [Field L] [NumberField L]

def family_height {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def finite_tuple_height {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def scaled_coordinate {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def translate_family {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def invariant_set_functional {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  family_height fun p : Fin N × Fin N => translate_family e x p.1 - translate_family e x p.2

def admissible_tuple {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def PrimePowerLogWindow {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def family_gauge {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : PrimePowerLogWindow e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def tuple_size {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ PrimePowerLogWindow e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def family_region {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (scaled_coordinate e x)}

def binary_coordinates (x : L) : Fin 2 → L := ![x, 1]

def coordinate_pairs (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (binary_coordinates '' S)

def transform_coordinates {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => w_arith.erdos_szemeredi_conjecture_1.four_point_expression p q r (binary_coordinates (e a))

def coordinate_set_condition {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  admissible_tuple e ∧ S ⊆ family_region e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ coordinate_pairs S, ∀ q ∈ coordinate_pairs S, ∀ r ∈ coordinate_pairs S, w_arith.erdos_szemeredi_conjecture_1.pair_family_condition ![p, q, r] →
      finite_tuple_height e ≤ finite_tuple_height (transform_coordinates e p q r)

def vector_pair_norm {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def extended_coordinate_tuple {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def ideal_point_condition {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def rational_ideal_condition {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def eval_nested_mv_polynomial {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def degree_scale_bound_1 (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def dedekind_error_bound (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def dedekind_lifting_condition : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), coordinate_set_condition e S → S.Finite → S.encard ≤ B

def dedekind_prime_condition_37 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), coordinate_set_condition e S → S.Finite → S.encard ≤ B

def Frame : Prop := dedekind_lifting_condition → dedekind_extension_condition_6

def family_gauge_condition : Prop := dedekind_prime_condition_37 → dedekind_pair_condition

def affine_ratio_height {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : PrimePowerLogWindow e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def tuple_height_weight {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : PrimePowerLogWindow e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def translated_family_height_lower_bound : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), admissible_tuple e → (∀ a, x ≠ e a) →
    invariant_set_functional e x - log 2 ≤ family_height (translate_family e x) - affine_ratio_height e x

def pair_valuation_condition : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    admissible_tuple e → (∀ a, x ≠ e a) → IsSquare (scaled_coordinate e x) → tuple_height_weight e x ≤ 3 / 4 * invariant_set_functional e x

def Local_1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    admissible_tuple e → (∀ a, x ≠ e a) → IsSquare (scaled_coordinate e x) →
      invariant_set_functional e x / 4 - log 2 ≤ family_height (translate_family e x) - family_gauge e x

def logarithmic_sum_bound : Prop := translated_family_height_lower_bound → pair_valuation_condition → Local_1

def coordinate_family_condition : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    admissible_tuple e → tuple_size e ≤ C * (finite_tuple_height e + 1)

def dedekind_extension_condition_4 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    admissible_tuple e → (∀ a, x ≠ e a) → ht x ≤ invariant_set_functional e x + C * (finite_tuple_height e + 1)

def pair_integrality_condition : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    admissible_tuple e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    invariant_set_functional e p ≤ η * (finite_tuple_height e + 1) → invariant_set_functional e q ≤ η * (finite_tuple_height e + 1) →
    invariant_set_functional e r ≤ η * (finite_tuple_height e + 1) →
      finite_tuple_height (transform_coordinates e (binary_coordinates p) (binary_coordinates q) (binary_coordinates r)) ≤ C * η * (finite_tuple_height e + 1) + C

def IntegralZeroSetBounds : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), coordinate_set_condition e S →
      {x ∈ S | ¬ (c * (ht x + finite_tuple_height e + 1) ≤ invariant_set_functional e x ∧ T ≤ ht x + finite_tuple_height e + 1)}.encard ≤ B

def subobject_modular_independence_condition : Prop := dedekind_extension_condition_4 → pair_integrality_condition → w_arith.erdos_szemeredi_conjecture_1.dedekind_field_condition → IntegralZeroSetBounds

def dedekind_coordinate_condition_2 : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = scaled_coordinate e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (finite_tuple_height e + 1 + ht (z i))

def uniform_error_bound_2 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), rational_ideal_condition P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        ideal_point_condition P e → admissible_tuple e → (∀ i a, x i ≠ e a) → eval_nested_mv_polynomial G e x ≠ 0 →
          ∑ i, family_height (translate_family e (x i)) ≤
            vector_pair_norm e x + ε * family_height (extended_coordinate_tuple e x) + err d C (log |(discr L : ℝ)|)

def smooth_frame_polynomial {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def shifted_coordinate_index {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def top_differential_form (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (smooth_frame_polynomial (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (smooth_frame_polynomial (k := k) p.1) - X (smooth_frame_polynomial (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (shifted_coordinate_index (N := N) q.1) - X (smooth_frame_polynomial (k := k) q.2))

def augmented_coordinate_condition {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = extended_coordinate_tuple E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.aev_100 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (top_differential_form N k)

def dedekind_norm_condition_1 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), rational_ideal_condition P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), augmented_coordinate_condition P Q E Y I hM hn

def pair_ideal_condition : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), rational_ideal_condition P → augmented_coordinate_condition P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.chart_height_condition b q (E a)) ∧ ∀ i a, Q.chart_height_condition b q (Y i - E a)

def dedekind_height_condition : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), rational_ideal_condition P → augmented_coordinate_condition P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.der_117 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def integral_parameter_log_height_le : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def projective_polynomial_condition_1 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), rational_ideal_condition P → augmented_coordinate_condition P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.CoordinateSubalgebra f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.coordinate_mem_linear_filtration _⟩ = extended_coordinate_tuple e x i) →
        admissible_tuple e → (∀ i a, x i ≠ e a) → Q.projective_height_1 (fun i => φ ⟨Q.x i, U.coordinate_mem_linear_filtration i⟩) ≤ vector_pair_norm e x

def dedekind_parameter_condition_3 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), rational_ideal_condition P → augmented_coordinate_condition P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.CoordinateSubalgebra f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_point_condition P e →
            eval_nested_mv_polynomial G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.coordinate_mem_linear_filtration _⟩ = extended_coordinate_tuple e x i

def dedekind_basis_condition : Prop :=
  dedekind_norm_condition_1 → pair_ideal_condition → dedekind_height_condition → integral_parameter_log_height_le → projective_polynomial_condition_1 → dedekind_parameter_condition_3 →
    (chart_fiber_height_condition → uniform_error_bound_2 degree_scale_bound_1) ∧ (parameter_fiber_height_condition → uniform_error_bound_2 dedekind_error_bound)

def pair_approximation_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), family_height (fun i => (v i : L)) = family_height v) ∧
      ∀ t : K, ht (t : L) = ht t

def family_region_condition : Prop := w_arith.erdos_szemeredi_conjecture_1.number_ring_ideal_factorization_condition → pair_approximation_property → dedekind_coordinate_condition_2

def dedekind_local_condition_29 : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → rational_ideal_condition P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      coordinate_set_condition e S → S.Finite → ideal_point_condition P e → S.encard ≤ B

def dedekind_global_condition_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    rational_ideal_condition P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      coordinate_set_condition e S → S.Finite → ideal_point_condition P e → S.encard ≤ B

def prime_polynomial_reduction_2 : Prop := uniform_error_bound_2 degree_scale_bound_1 → Local_1 → coordinate_family_condition → IntegralZeroSetBounds → dedekind_coordinate_condition_2 → pair_approximation_property → dedekind_local_condition_29

def number_field_reduction_condition : Prop := uniform_error_bound_2 dedekind_error_bound → Local_1 → coordinate_family_condition → IntegralZeroSetBounds → dedekind_global_condition_8

def dedekind_uniform_bound_condition_1 : Prop := (dedekind_local_condition_29 → dedekind_lifting_condition) ∧ (dedekind_global_condition_8 → dedekind_prime_condition_37)

def PoleBoundData : Prop :=
  Frame → translated_family_height_lower_bound → pair_valuation_condition → logarithmic_sum_bound → coordinate_family_condition → dedekind_extension_condition_4 → pair_integrality_condition →
    w_arith.erdos_szemeredi_conjecture_1.dedekind_field_condition → subobject_modular_independence_condition → w_arith.erdos_szemeredi_conjecture_1.number_ring_ideal_factorization_condition → family_region_condition →
    dedekind_norm_condition_1 → pair_ideal_condition → dedekind_height_condition → integral_parameter_log_height_le → projective_polynomial_condition_1 → dedekind_parameter_condition_3 →
    dedekind_basis_condition → pair_approximation_property → prime_polynomial_reduction_2 → dedekind_uniform_bound_condition_1 → number_field_lattice_condition_1

def weierstrass_local_bound : Prop :=
  family_gauge_condition → translated_family_height_lower_bound → pair_valuation_condition → logarithmic_sum_bound → coordinate_family_condition → dedekind_extension_condition_4 → pair_integrality_condition →
    w_arith.erdos_szemeredi_conjecture_1.dedekind_field_condition → subobject_modular_independence_condition →
    dedekind_norm_condition_1 → pair_ideal_condition → dedekind_height_condition → integral_parameter_log_height_le → projective_polynomial_condition_1 → dedekind_parameter_condition_3 →
    dedekind_basis_condition → number_field_reduction_condition → dedekind_uniform_bound_condition_1 → number_field_approximation_condition

end is_local_equation_pair

end Corollaries_1
