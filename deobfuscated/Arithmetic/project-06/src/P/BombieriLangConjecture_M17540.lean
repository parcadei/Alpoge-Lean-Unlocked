module
public import P.ExistsChartForParameterFiber_M56807

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial Module AbcStatement_1

def bombieri_lang_conjecture_6 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (n : ℕ), 0 < n →
    IsGeneralType_1 k V.coordinate_field_of_two_families n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.bombieri_field_condition F

def bombieri_lang_conjecture_8 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (n : ℕ), 0 < n →
    ∀ Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families, Y.projective_image_condition_at_index n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.bombieri_field_condition F

def field_extension_degree_condition_1 (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  HasTrdeg_1 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm_1 k K n m), IndependentRatios_1 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn_1 k n m (O : Set K) (ω i)

def bombieri_lang_condition_1 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (n : ℕ), 0 < n →
    field_extension_degree_condition_1 k V.coordinate_field_of_two_families n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.bombieri_field_condition F

def finite_subalgebra_cover_of_valuations : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), HasTrdeg_1 k K n →
    Nonempty (ProjectiveImageCriterion k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, subalgebra_dimension_condition n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def bombieri_lang_conjecture_17 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg_1 k K n → HasTrdeg_1 ℚ K n

def bombieri_lang_condition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), HasTrdeg_1 ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def bombieri_lang_conjecture_15 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : PluriForm_1 k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => wedgeD_1 k n (z e)) =
          ∏ e, (Matrix.of fun i j => aev_100 j (z e i)).det

def regular_differential_of_det_expansions : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.chart_fiber_condition b q (c a)) ∧
      (∀ a e i, P.chart_fiber_condition b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.aev_100 j (z a e i)).det) →
    P.is_regular_differential m 0 f

def uniform_bombieri_lang_condition_4 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : ProjectiveImageCriterion k K), 0 < n → Y.projective_image_condition_at_index n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def bombieri_lang_hypothesis : Prop :=
  witt_lift_valuation_condition → bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → regular_differential_of_det_expansions →
    uniform_bombieri_lang_condition_4

def bombieri_lang_geometric_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.coordinate_field_of_two_families), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.bombieri_field_condition F

def projective_image_criterion_nonempty : Prop :=
  ∀ (k : Type) [Field k] (V : HomogeneousPrimeIdeal k), Nonempty (ProjectiveImageCriterion k V.coordinate_field_of_two_families)

def bombieri_lang_arithmetic_condition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (ProjectiveImageCriterion k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : ProjectiveImageCriterion k K, ∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), localization_at_prime_1 (A j) p ⊆ Y.localRing_1 b q

def regularity_on_projective_image_local_rings : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → PluriForm_1 k K n m),
    Nonempty (ProjectiveImageCriterion k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        IsRegularOn_1 k n m (O : Set K) (ω i)) →
      ∃ Y : ProjectiveImageCriterion k K, ∀ i b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)),
        IsRegularOn_1 k n m (Y.localRing_1 b q) (ω i)

def integrally_closed_of_regular_localizations : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def weak_bombieri_lang : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    subalgebra_dimension_condition n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ localization_at_prime_1 A p) → y ∈ localization_at_prime_1 A q

def strong_bombieri_lang : Prop := integrally_closed_of_regular_localizations → weak_bombieri_lang

def bombieri_bound_condition : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    subalgebra_dimension_condition n A → HasTrdeg_1 k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, IsDivisorial_1 k n O ∧ (O : Set K) = localization_at_prime_1 A p

def bombieri_lang_hypothesis_1 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ localization_at_prime_1 A q) →
      (∀ z ∈ localization_at_prime_1 A q, ∃ c : Fin n → K, (∀ i, c i ∈ localization_at_prime_1 A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : PluriForm_1 k K n m,
        IsRegularOn_1 k n m (localization_at_prime_1 A p) ω → ∃ h ∈ localization_at_prime_1 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD_1 k n y : PluriForm_1 k K n m)

def bombieri_lang_uniformity_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : PluriForm_1 k K n m),
    IsRegularOn_1 k n m Set.univ ω

def bombieri_lang_conclusion : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    subalgebra_dimension_condition n A → HasTrdeg_1 k K n → ∀ ω : PluriForm_1 k K n m,
      (∀ O : ValuationSubring K, IsDivisorial_1 k n O → IsRegularOn_1 k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, IsRegularOn_1 k n m (localization_at_prime_1 A q) ω

def tensor_regularity_from_valuation_tests : Prop :=
  weak_bombieri_lang → bombieri_bound_condition → bombieri_lang_hypothesis_1 → bombieri_lang_uniformity_2 →
    bombieri_lang_conclusion

def bombieri_lang_exceptional_locus_condition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : ProjectiveImageCriterion k K),
    Y.projective_image_condition_at_index n → IsGeneralType_1 k K n

def bombieri_lang_density_condition : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : ProjectiveImageCriterion ℚ K), Y.projective_image_condition_at_index 1

def bombieri_lang_conjecture_16 : Prop :=
  ∀ V : HomogeneousPrimeIdeal ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.bombieri_field_condition ℚ

end w_arith.V.SchemeSetting_1
