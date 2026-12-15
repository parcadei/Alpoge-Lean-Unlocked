import P.PairHeightBound_M35364
import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing Module IntermediateField Filter Height NumberField Polynomial WithZero
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor separates_subsets PolynomialLinearAlgebra_1
open scoped Classical LaurentSeries

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

def weighted_moment_condition (x : PadicComplexValuation K L) (u : L) (J : L →ₐ[K] K⸨X⸩) : Prop := J u = HahnSeries.single 1 1 ∧ ∀ z, (J z).order = x.valuation_pow_degree_le_of_total_degree_le z

def TranslationInvariantForms {A : Type} [CommRing A] [Algebra K A] {n : ℕ} (u : A) (c : Fin n → K) (q : Fin n → Fin n → Fin n → K)
    (w : Fin n → A) : Prop := ∀ i, w i = algebraMap K A (c i) + u * ∑ a, ∑ a', q i a a' • (w a * w a')

variable (K L) in
structure PowerSeriesFrobeniusLift : Type where
  n : ℕ
  u : L
  w : Fin n → L
  q : Fin n → Fin n → Fin n → K
  z : ℕ → L

structure PowerSeriesFrobeniusLift.Num_100 (Δ : PowerSeriesFrobeniusLift K L) (g : ℕ) (x : PadicComplexValuation K L) : Prop where
  ord : x.valuation_pow_degree_le_of_total_degree_le Δ.u = 1
  reg : ∀ i, x.1 (Δ.w i) ≤ 1
  sys : TranslationInvariantForms Δ.u (fun i => x.ev (Δ.w i)) Δ.q Δ.w
  pole : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), Δ.z k ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x) ∧ Δ.z k * Δ.u ^ k ∈ Set.range Δ.w ∧
    x.ev (Δ.z k * Δ.u ^ k) = 1

def PowerSeriesFrobeniusLift.BoundedFiltration (Δ : PowerSeriesFrobeniusLift K L) (g : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (b : Set K) : Prop :=
  (∀ i, x.ev (Δ.w i) ∈ b) ∧ (∀ i a a', Δ.q i a a' ∈ b) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, (y j).ev (Δ.z k) ∈ b

def quadruple_pair_condition (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) : Prop := x ∉ Set.range y ∧ Function.Injective y

def local_approximation_condition (g : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (t : L) (z : ℕ → L) (b : Set K) : Prop := ∀ J, weighted_moment_condition x t J →
  ∀ k ∈ Set.Icc (2 * g) (4 * g), z k ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x) ∧ (J (z k)).coeff (-k) = 1 ∧ (∀ n, (J (z k)).coeff n ∈ b) ∧
    ∀ j, (y j).ev (z k) ∈ b

section
variable {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L} (S : RelativeDifferentialPointData Φ d)

def DominatedFunctional (U : Set L) (κ : L) : Prop := ∃ i, S.A i ≠ 0 ∧ ∀ j, κ ^ Φ.k * S.B j / S.A i ∈ U

def wit_100 (y : Fin m → PadicComplexValuation K L) : Prop := (∀ (P : PadicComplexValuation K L) v, P.1 v ≤ 1 → DominatedFunctional S {z | P.1 z ≤ 1} (d v)) ∧
  ∀ j v, DominatedFunctional S {z | (y j).1 z ≤ 1} (d v / v)

def AuxiliarySizeBounds (x : PadicComplexValuation K L) (u : L) (b : Set K) : Prop := DominatedFunctional S {z | x.1 z ≤ 1 ∧ x.ev z ∈ b} (d u)

end

section
variable {W : ValuationSubring K} {f : L} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q) (i : Fin m)

abbrev absolute_value_subring_1 : Subring L := (ν.sum_abs_log_finite_places_le i).exists_column_choice_for_det_product f

abbrev frobenius_lift_compatibility (P : PadicComplexValuation K L) : Prop := exists_column_choice_for_det_product W f (exists_etale_factorization_1 W P) = absolute_value_subring_1 ν i

end

abbrev integral_mul_sum_sub_pow_eq_zero (P : PadicComplexValuation K L) (f : L) : L := f - algebraMap K L (P.ev f)

def frobenius_lift_bound_1 (g : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (τ : L) (T : Finset (PowerSeriesFrobeniusLift K L)) (N : ℕ) (h : ℝ) : Prop :=
  ∃ s : Finset K, ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* K), ↑s ⊆ Set.range σ →
    ∃ (μ : InfinitePlace E → E) (μ' : FinitePlace E → E), (∀ v, ∃ Δ ∈ T, σ (μ v) = x.ev (τ / Δ.u) ∧ ∃ χ : K →+* ℂ,
      (∀ a, ‖χ (σ a)‖ = v a) ∧ Δ.BoundedFiltration g x y {a | ‖χ a‖ ≤ N}) ∧ (∀ v, ∃ Δ ∈ T, σ (μ' v) = x.ev (τ / Δ.u) ∧
        ∃ W : ValuationSubring K, (∀ a, σ a ∈ W ↔ v a ≤ 1) ∧ Δ.BoundedFiltration g x y {a | (N : K) * a ∈ W}) ∧
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v))) ≤
        finrank ℚ E * h

variable {F : Type} [Field F] [Algebra F K]

structure DifferentialAffineModel (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (x : PadicComplexValuation K L) (τ : L) : Prop where
  const : ∀ c, ψ (algebraMap F A c) = algebraMap K L (algebraMap F K c)
  finite : Algebra.FiniteType F A
  param : x.valuation_pow_degree_le_of_total_degree_le τ = 1
  lead : ∀ a, x.valuation_pow_degree_le_of_total_degree_le (ψ a) = a.1.order ∧ x.ev (ψ a / τ ^ a.1.order) = algebraMap F K a.1.leadingCoeff
  reg : ∀ a, ∀ P ≠ x, P.1 (ψ a) ≤ 1
  span : ∀ k : ℕ, galois_double_theta_translate (k • field_range_le_of_ratios_generate x) ≤ Submodule.span K (Set.range ψ)

structure GeneratingValuationEmbedding (P : Pair F) (ι : P.C.field →+* L) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) : Prop where
  const : ∀ c, ι (algebraMap F _ c) = algebraMap K L (algebraMap F K c)
  top : adjoin K (Set.range ι) = ⊤
  prime_matrix_condition_of_siegel_geometry : has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry K L = P.C.prime_matrix_condition_of_siegel_geometry
  degree : m = P.residue_degree_eq_finrank_of_surjective
  exists_uniform_weight_relation : quadruple_pair_condition x y
  point : ∀ f, x.1 (ι f) ≤ 1 ↔ f ∈ localRing_1 P.x.exists_balanced_affine_rescaling
  divisor : ∀ f, (∀ z ∈ P.Δ, regular_at_point z f) → ∀ j, (y j).1 (ι f) < 1

end

section
variable (𝒰 : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω)
  (M : IntermediateField K Ω)

variable (E) in
structure BoundedLieWordFunctional : Prop where
  fn : Mie_100 K M
  closed : ∀ z, IsAlgebraic M z → z ∈ M
  bounded : ∀ (n : ℕ) (w : ∀ k, L k), (∀ᶠ k in 𝒰, (exists_monic_division_degree_bound (E k) (w k))⁻.degree ≤ n) → ℓ w ∈ M

structure ValuationUltraproduct (π : (∀ k, PadicComplexValuation (E k) (L k)) → PadicComplexValuation K M) : Prop where
  surj : Function.Surjective π
  inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k
  val : ∀ P (z : M) w (n : ℤ), z = ℓ w → ((π P).1 z ≤ exp n ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ exp n)
  ev : ∀ P (z : M) w, z = ℓ w → (π P).ev z = e fun k => (P k).ev (w k)
  pole : ∀ P (z : M) w (n : ℕ), z = ℓ w → (z ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate (π P)) ↔ ∀ᶠ k in 𝒰, w k ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate (P k)))

end

def complex_operator_principle (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], PadicComplexValuation K L → L → (L →ₐ[K] K⸨X⸩) → Prop) : Prop :=
  field_extension_predicate_condition fun K L _ _ _ => ∀ (x : PadicComplexValuation K L) u J, weighted_moment_condition x u J → P x u J

def transcendental_place_principle (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → PadicComplexValuation K L}, TranscendentalPlaceData W f Q → Fin m → Prop) : Prop := transcendental_place_principle_1 fun ν => ν.IsMeromorphicUnitAtCusp → ∀ i, P ν i

def uniform_field_map_condition (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → ℕ → Prop) : Prop := product_ring_map_principle fun 𝒰 {E L} _ _ _ {K _} _ _ _ e ℓ =>
  ∀ [∀ k, IsAlgClosed (E k)] [∀ k, CharZero (E k)] [∀ k, Mie_100 (E k) (L k)] [IsAlgClosed K] (g : ℕ),
    (∀ k, prime_matrix_condition_of_siegel_geometry (E k) (L k) = g) → P 𝒰 e ℓ g

def local_frame_compatibility (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra K L], Prop) :
    Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K], P F K L

def absolute_value_growth_condition : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (x : PadicComplexValuation K L) (u : L), (x.valuation_pow_degree_le_of_total_degree_le u = 1 ↔ ∃ J, weighted_moment_condition x u J) ∧
  ∀ J, weighted_moment_condition x u J → ∀ z, (∀ n : ℤ, x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0) ∧
    (∀ n : ℤ, x.1 z ≤ exp n → (J z).coeff (-n) = x.ev (z * u ^ n)) ∧
      ∀ n l : ℤ, (J (z * u ^ n)).coeff (l + n) = (J z).coeff l

def GradedCoefficientSystem : Prop := complex_operator_principle fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → frame_valuation_condition_1 d C → ∀ φ,
  (∀ P ≠ x, P.1 φ ≤ exp (C P)) → (J (φ / d u)).coeff (-1) = 0

def ideal_character_condition : Prop := complex_operator_principle fun {K L} _ _ _ x u J => ∀ (d : Derivation K L L) C, d ≠ 0 → frame_valuation_condition_1 d C → ∀ (k : ℕ)
  (a : Fin k → K), (∀ φ ∈ galois_double_theta_translate C, ∑ i, a i * (J (φ / d u)).coeff i = 0) →
    ∃ z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x), ∀ i : Fin k, (J z).coeff (-i - 1) = a i

def bombieri_lang_height_hypothesis : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (W : ValuationSubring K) (n : ℕ)
  (l : Dual K V) (l' : Fin n → Dual K V), (∀ v, l v = 0 ∨ ∃ i, W.valuation (l v) ≤ W.valuation (l' i v)) →
    ∃ a : Fin n → K, (∀ i, a i ∈ W) ∧ l = ∑ i, a i • l' i

def absolute_height_condition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (ρ : K) (c : Fin n → K)
  (q : Fin n → Fin n → Fin n → K) (w : Fin n → K⸨X⸩), 0 < N →
  TranslationInvariantForms (HahnSeries.single 1 ρ) c q w → (∀ i, ∀ l < 0, (w i).coeff l = 0) →
  (∀ R : Subring K, ρ = N ^ 3 → (∀ i, N * c i ∈ R) → (∀ i a a', N * q i a a' ∈ R) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ R) ∧
    ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → n ≤ N → (∀ i, ‖χ (c i)‖ ≤ N) → (∀ i a a', ‖χ (q i a a')‖ ≤ N) →
      ∀ i, ∀ l ≠ 0, ‖χ ((w i).coeff l)‖ ≤ 1

def System : Prop := valuation_subring_predicate_condition_2 fun {K L} _ _ _ W f => ∀ (x : PadicComplexValuation K L) (u : L), u ≠ 0 →
  (∀ z ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W x), integral_mul_sum_sub_pow_eq_zero x z / u ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W x)) → ∀ s : Finset L, (∀ z ∈ s, z ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W x)) →
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), ↑s ⊆ Set.range w ∧ (∀ i, w i ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W x)) ∧
      (∀ i a a', q i a a' ∈ W) ∧ TranslationInvariantForms u (fun i => x.ev (w i)) q w

def analytic_regularity_hypothesis_2 : Prop := complex_operator_principle fun {K _} _ _ _ _ _ J => ∀ z, ∃ s : Finset K,
  ∀ n, (J z).coeff n ∈ Subfield.closure (s : Set K)

def absolute_value_condition : Prop := transcendental_place_principle fun {K L} _ _ _ {W f _ Q} ν i => ((Q i).valuation_pow_degree_le_of_total_degree_le (integral_mul_sum_sub_pow_eq_zero (Q i) f) = 1 ∧
  integral_mul_sum_sub_pow_eq_zero (Q i) f ∈ absolute_value_subring_1 ν i ∧ (ν.sum_abs_log_finite_places_le i).2.valuation_pow_degree_le_of_total_degree_le ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error (integral_mul_sum_sub_pow_eq_zero (Q i) f)) = 1) ∧
  (∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.exists_column_choice_for_det_product f = absolute_value_subring_1 ν i → b = ν.sum_abs_log_finite_places_le i) ∧
  (∀ z, z ∈ absolute_value_subring_1 ν i ↔ z ∈ (ν.sum_abs_log_finite_places_le i).1.V ∧ ∀ P : PadicComplexValuation K L, frobenius_lift_compatibility ν i P → P.1 z ≤ 1) ∧
  (∀ P, frobenius_lift_compatibility ν i P → P.valuation_pow_degree_le_of_total_degree_le (integral_mul_sum_sub_pow_eq_zero P f) = 1 ∧ (P ≠ Q i → P.1 (integral_mul_sum_sub_pow_eq_zero (Q i) f) = 1 ∧ P ∉ Set.range Q)) ∧
  ∀ z ∈ absolute_value_subring_1 ν i, (Q i).ev z ∈ W ∧ integral_mul_sum_sub_pow_eq_zero (Q i) z / integral_mul_sum_sub_pow_eq_zero (Q i) f ∈ absolute_value_subring_1 ν i ∧
    (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) ≤ 1 ∧ (W.valuation ((Q i).ev z) < 1 ↔ (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) < 1)

def Count_1 : Prop := transcendental_place_principle fun {K L} _ _ _ {_ _ _ _} ν i => ∀ (D : Isr_100 K L), ∀ z ∈ galois_double_theta_translate D, (ν.sum_abs_log_finite_places_le i).1.V.valuation z = 1 →
  (∀ P, frobenius_lift_compatibility ν i P → D P = 0) → (ν.sum_abs_log_finite_places_le i).2.valuation_pow_degree_le_of_total_degree_le ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) ≤ D.degree

def number_field_absolute_condition : Prop := transcendental_place_principle fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J → ∀ z ∈ absolute_value_subring_1 ν i,
  (∀ l, (J z).coeff l ∈ W) ∧ ∀ n : ℕ, (∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1) ↔
    (ν.sum_abs_log_finite_places_le i).2.1 ((ν.sum_abs_log_finite_places_le i).1.dist_le_of_rare_residue_error z) ≤ exp (-n : ℤ)

def LocalGermData : Prop := transcendental_place_principle fun {K L} _ _ _ {W f _ Q} _ i => ∀ J, weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J → ∀ k : ℕ,
  2 * prime_matrix_condition_of_siegel_geometry K L ≤ k → ∃ z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i)), (J z).coeff (-k) = 1 ∧ ∀ l ≤ 0, (J z).coeff l ∈ W

def dedekind_ideal_inequality_condition : Prop := transcendental_place_principle fun {_ _} _ _ _ {W f _ Q} ν i => ∀ J, weighted_moment_condition (Q i) (integral_mul_sum_sub_pow_eq_zero (Q i) f) J → ∀ k : ℕ,
  ∀ z ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate (Q i)), (∀ l ≤ 0, (J z).coeff l ∈ W) → z * integral_mul_sum_sub_pow_eq_zero (Q i) f ^ k ∈ absolute_value_subring_1 ν i ∧ ∀ j, (Q j).ev z ∈ W

def IndependentTriple : Prop := transcendental_place_principle_1 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : ResidueDerivationData_1 W f) (b : PolynomialIdentityWitness L W), b.1 ∈ exists_bounded_irreducible_cover W f → b ∉ ν.N →
  (∀ V ∈ exists_bounded_irreducible_cover W f, V ≠ b.1 → 2 * V.g - 1 + ν.filtration_data_of_injective_cast V ≤ (c.E V).degree) →
  2 * b.1.g + ν.filtration_data_of_injective_cast b.1 ≤ (c.E b.1).degree ∨ b.1.g = 0 ∧ (c.E b.1).degree = 0 ∧
    (∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = b.1 → a'.1 = b.1 → a.exists_column_choice_for_det_product f = a'.exists_column_choice_for_det_product f → a = a') →
  ∃ z ∈ galois_double_theta_translate c.D, (∀ V ∈ exists_bounded_irreducible_cover W f, z ∈ V.V) ∧ b.2.1 (b.1.dist_le_of_rare_residue_error z) = exp (c.E b.1 b.2)

def CommonFormallyEtaleHypersurfaceChart : Prop := transcendental_place_principle fun {K L} _ _ _ {W f m Q} ν i => ν.ValuationPatchCover → 3 < 2 * prime_matrix_condition_of_siegel_geometry K L + m →
  ∀ (d : Derivation K L L) C, d ≠ 0 → frame_valuation_condition_1 d C → ∃ η ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j) - field_range_le_of_ratios_generate (Q i))),
    (∀ V ∈ exists_bounded_irreducible_cover W f, η / d f ^ 16 ∈ V.V) ∧ subring_element_condition (absolute_value_subring_1 ν i) (η / d f ^ 16)

def box_parametrization_principle : Prop := transcendental_place_principle_1 fun {K L} _ _ _ {W f _ Q} ν => ν.IsMeromorphicUnitAtCusp → ν.ValuationPatchCover → ∀ (d : Derivation K L L) C, d ≠ 0 →
  frame_valuation_condition_1 d C → ∀ η ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (Q j))), (∀ V ∈ exists_bounded_irreducible_cover W f, η / d f ^ 16 ∈ V.V) →
    ∀ (V : ValuationExtensionWithFrame L W) t, TranslatedFrame K V.V t → η / d t ^ 16 ∈ V.V

def period_witness_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (m : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (d : Derivation K L L) C,
  quadruple_pair_condition x y → 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → d ≠ 0 → frame_valuation_condition_1 d C → ∃ Δ : PowerSeriesFrobeniusLift K L, Δ.Num_100 (prime_matrix_condition_of_siegel_geometry K L) x ∧
    Δ.BoundedFiltration (prime_matrix_condition_of_siegel_geometry K L) x y W ∧ ∃ η ∈ galois_double_theta_translate (16 • (C + ∑ j, field_range_le_of_ratios_generate (y j))), (exists_etale_factorization_1 W x).valuation (η / d Δ.u ^ 16) = 1 ∧
      ∀ (V : ValuationExtensionWithFrame L W) t, TranslatedFrame K V.V t → η / d t ^ 16 ∈ V.V

def absolute_value_condition_87 : Prop := relative_differential_point_principle fun {_ L} _ _ _ {_ _} S => ∀ (U : ValuationSubring L) γ κ, S.Pol_100 U γ →
  (DominatedFunctional S U κ ↔ U.valuation κ ≤ U.valuation γ)

def submodule_growth_condition : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (Φ : MarkedFamilyRationalFunctions) (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (m : ℕ)
  (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L), quadruple_pair_condition x y → 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → wit_100 S y →
    ∃ Δ : PowerSeriesFrobeniusLift K L, Δ.Num_100 (prime_matrix_condition_of_siegel_geometry K L) x ∧ Δ.BoundedFiltration (prime_matrix_condition_of_siegel_geometry K L) x y W ∧ AuxiliarySizeBounds S x Δ.u W

def SeparatingFormFamily : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (Φ : MarkedFamilyRationalFunctions) (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (m : ℕ)
  (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L), quadruple_pair_condition x y → 2 < 2 * prime_matrix_condition_of_siegel_geometry K L + m → wit_100 S y → ∃ T : Finset (PowerSeriesFrobeniusLift K L),
    (∀ Δ ∈ T, Δ.Num_100 (prime_matrix_condition_of_siegel_geometry K L) x) ∧ ∀ W : ValuationSubring K, cartier_image_condition W →
      ∃ Δ ∈ T, Δ.BoundedFiltration (prime_matrix_condition_of_siegel_geometry K L) x y W ∧ AuxiliarySizeBounds S x Δ.u W

def Core : Prop := uniform_field_map_condition fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∃ M : IntermediateField K Ω, BoundedLieWordFunctional 𝒰 E ℓ M

def MarkedSubalgebraFamily : Prop := uniform_field_map_condition fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ _ => ∀ M : IntermediateField K Ω, BoundedLieWordFunctional 𝒰 E ℓ M →
  ∃ π, ValuationUltraproduct 𝒰 e ℓ M π

def number_field_absolute_bound_12 : Prop := uniform_field_map_condition fun 𝒰 {E _} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π,
  BoundedLieWordFunctional 𝒰 E ℓ M → ValuationUltraproduct 𝒰 e ℓ M π → prime_matrix_condition_of_siegel_geometry K M = g

def absolute_value_condition_26 : Prop := uniform_field_map_condition fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ e ℓ g => ∀ (M : IntermediateField K Ω) π x
  (Δ : PowerSeriesFrobeniusLift K M), BoundedLieWordFunctional 𝒰 E ℓ M → ValuationUltraproduct 𝒰 e ℓ M π → Δ.Num_100 g (π x) → ∃ Δ' : ∀ k, PowerSeriesFrobeniusLift (E k) (L k),
    (∀ k, (Δ' k).n = Δ.n) ∧ (Δ.u = ℓ fun k => (Δ' k).u) ∧ (∀ᶠ k in 𝒰, (Δ' k).Num_100 g (x k)) ∧ ∀ (m : ℕ)
      (y : ∀ k, Fin m → PadicComplexValuation (E k) (L k)) (b : Set K) (b' : ∀ k, Set (E k)), (∀ a, e a ∈ b → ∀ᶠ k in 𝒰, a k ∈ b' k) →
      Δ.BoundedFiltration g (π x) (fun j => π fun k => y k j) b → ∀ᶠ k in 𝒰, (Δ' k).BoundedFiltration g (x k) (y k) (b' k)

def archimedean_bound_condition_16 : Prop := uniform_field_map_condition fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ _ => ∀ (M : IntermediateField K Ω)
  (Φ : MarkedFamilyRationalFunctions) (d : ∀ k, Derivation (E k) (L k) (L k)) (S : ∀ k, RelativeDifferentialPointData Φ (d k)), BoundedLieWordFunctional 𝒰 E ℓ M →
  (∀ k, adjoin (E k) (specialization_at_marked_point (S k).q) = ⊤) → ∃ (δ : Derivation K M M) (R : RelativeDifferentialPointData Φ δ), ∀ i,
    (R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0) ∧ ∀ j (v c : M) v' c', v = ℓ v' → c = ℓ c' →
      ((δ v / c) ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => (d k (v' k) / c' k) ^ Φ.k * (S k).B j / (S k).A i

def Bounded_1 : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (g m : ℕ), 2 < 2 * g + m → ∃ N : ℕ+, field_extension_predicate_condition fun K L _ _ _ =>
  ∀ (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L), prime_matrix_condition_of_siegel_geometry K L = g →
  adjoin K (specialization_at_marked_point S.q) = ⊤ → quadruple_pair_condition x y → wit_100 S y → ∃ T : Finset (PowerSeriesFrobeniusLift K L), (∀ Δ ∈ T, Δ.Num_100 g x ∧ Δ.n ≤ N) ∧
    ∀ β, InvariantBoundaryPotential β → ∃ Δ ∈ T, Δ.BoundedFiltration g x y (β N) ∧ AuxiliarySizeBounds S x Δ.u (β N)

def absolute_value_comparison_condition_10 : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (Φ : MarkedFamilyRationalFunctions) (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (x : PadicComplexValuation K L) (τ : L)
  a b, x.valuation_pow_degree_le_of_total_degree_le τ = 1 → S.Pol_100 x.1.valuationSubring (d τ) → LocalPolynomialReduction x.1.valuationSubring S.A a →
  LocalPolynomialReduction x.1.valuationSubring S.B b → ∃ l ≠ 0, ∀ u β, x.valuation_pow_degree_le_of_total_degree_le u = 1 → AuxiliarySizeBounds S x u β →
    ∃ i, ∀ j, ∃ G ∈ β, l * b j = G * a i * x.ev (τ / u) ^ Φ.k

def absolute_value_comparison_condition_17 : Prop := local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (g m n n' k : ℕ) (N : ℕ+) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (τ : L)
  (T : Finset (PowerSeriesFrobeniusLift K L)) (a : Fin n → F) (b : Fin n' → F) (l : K), 0 < k → a ≠ 0 → b ≠ 0 → l ≠ 0 →
  (∀ β, InvariantBoundaryPotential β → ∃ Δ ∈ T, Δ.BoundedFiltration g x y (β N) ∧ ∃ i, ∀ j, ∃ G ∈ β N,
    l * algebraMap F K (b j) = G * algebraMap F K (a i) * x.ev (τ / Δ.u) ^ k) →
    frobenius_lift_bound_1 g x y τ T N ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log N)

def RationalUltrascale : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (g m N : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) (Δ : PowerSeriesFrobeniusLift K L) (ρ : K),
  0 < g → 0 < N → quadruple_pair_condition x y → Δ.Num_100 g x → (∀ R : Subring K, ρ = N ^ 3 → Δ.BoundedFiltration g x y {a | (N : K) * a ∈ R} →
    local_approximation_condition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) R) ∧ ∀ χ : K →+* ℂ, ρ = (8 * N ^ 5 : K)⁻¹ → Δ.n ≤ N →
      Δ.BoundedFiltration g x y {a | ‖χ a‖ ≤ N} → local_approximation_condition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) {a | ‖χ a‖ ≤ 1}

def FieldPointFunctor : Prop := local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (m : ℕ) (x : PadicComplexValuation K L)
  (y : Fin m → PadicComplexValuation K L) τ, DifferentialAffineModel A ψ x τ → quadruple_pair_condition x y → ∃ s : Finset K, ∀ (E : Type) [Field E] [Algebra F E]
    (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ → ∃ χ : Fin m → A →ₐ[F] E, Function.Injective χ ∧
      ∀ j a, σ (χ j a) = (y j).ev (ψ a)

def number_field_absolute_value_condition_13 : Prop := local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (ψ : A →+* L) (g m : ℕ) (x : PadicComplexValuation K L)
  (y : Fin m → PadicComplexValuation K L) τ t z, DifferentialAffineModel A ψ x τ → quadruple_pair_condition x y → x.valuation_pow_degree_le_of_total_degree_le t = 1 → ∃ s : Finset K, ∀ (E : Type) [Field E]
    [Algebra F E] (σ : E →ₐ[F] K) (χ : Fin m → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (μ : E) (b : Set K),
    ↑s ⊆ Set.range σ → (∀ j a, σ (χ j a) = (y j).ev (ψ a)) → σ μ = x.ev (τ / t) → (∀ a, σ a ∈ b → v a ≤ 1) →
      local_approximation_condition g x y t z b → ∃ ι, local_character_expansion_condition g χ v ι μ

def DirectedValuationComplex : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A)
  (ψ : A →+* L) (g m : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) τ T h, 0 < g → m = finrank F (A ⧸ I) → DifferentialAffineModel A ψ x τ →
  quadruple_pair_condition x y → (∀ a ∈ I, ∀ j, (y j).1 (ψ a) < 1) → (∀ Δ ∈ T, Δ.Num_100 g x ∧ Δ.n ≤ N) → frobenius_lift_bound_1 g x y τ T N h →
    sharp_mordell_bound_for_ideal_height g I (finrank ℚ F * (h + c))

def binary_value_condition_2 : Prop := ∀ N : ℕ, 0 < N → ∃ c : ℝ, local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (m n : ℕ) (x : PadicComplexValuation K L)
  (y : Fin m → PadicComplexValuation K L) (t : L) T h (α : Fin n → F), t ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x) → x.valuation_pow_degree_le_of_total_degree_le t = -1 → quadruple_pair_condition x y → (∃ i i', α i ≠ α i') →
  (∀ i, ∃ j, algebraMap F K (α i) = (y j).ev t) → (∀ Δ ∈ T, Δ.Num_100 0 x) → frobenius_lift_bound_1 0 x y t⁻¹ T N h →
    vector_height α ≤ finrank ℚ F * (h + c)

def number_field_absolute_value_condition_8 : Prop := local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) j I,
  GeneratingValuationEmbedding P ι x y → is_local_expansion P.x j → P.regular_ideal_condition j I → ∃ ψ τ, DifferentialAffineModel (regular_away_from_pole_algebra j) ψ x τ ∧
    m = finrank F (regular_away_from_pole_algebra j ⧸ I) ∧ ∀ a ∈ I, ∀ i, (y i).1 (ψ a) < 1

def archimedean_place_condition_1 : Prop := local_frame_compatibility fun F K L _ _ _ _ _ _ => ∀ (P : Pair F) ι (m : ℕ) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L) u f,
  GeneratingValuationEmbedding P ι x y → P.monic_regularity_divisor_and_generator u f → P.C.prime_matrix_condition_of_siegel_geometry = 0 ∧ ι u ∈ galois_double_theta_translate (field_range_le_of_ratios_generate x) ∧ x.valuation_pow_degree_le_of_total_degree_le (ι u) = -1 ∧
    (Function.Injective fun j => (y j).ev (ι u)) ∧ ∀ a : K, aeval a f = 0 ↔ ∃ j, a = (y j).ev (ι u)

def SmoothHomogeneousPresentation : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ), Φ.pair_weight_condition Φ.s Φ.r Φ.k m P w → ∃ (L : Type)
    (_ : Field L) (_ : Algebra K L) (_ : Mie_100 K L) (ι : P.C.field →+* L) (x : PadicComplexValuation K L) (y : Fin m → PadicComplexValuation K L)
    (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* K) (a : Fin Φ.ν → E)
    (b : Fin Φ.ν' → E), GeneratingValuationEmbedding P ι x y ∧ adjoin K (specialization_at_marked_point S.q) = ⊤ ∧ wit_100 S y ∧
      (∀ τ, x.valuation_pow_degree_le_of_total_degree_le τ = 1 → S.Pol_100 x.1.valuationSubring (d τ)) ∧ LocalPolynomialReduction x.1.valuationSubring S.A (σ ∘ a) ∧
      LocalPolynomialReduction x.1.valuationSubring S.B (σ ∘ b) ∧ w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

def Moc_101 : Prop := sharp_mordell_reduction_1

structure ArithmeticSpanPrerequisites : Prop extends separates_subsets.HomogeneousSpanBounds

structure SpanAbsoluteValueHypotheses : Prop extends h_arg_5303 : FiniteSpanBounds.ArithmeticSpanPrerequisites where
  finite_span_bound_2 : FiniteSpanBounds.absolute_value_growth_condition

structure GradedSpanHypotheses : Prop extends h_arg_1408 : FiniteSpanBounds.SpanAbsoluteValueHypotheses where
  graded_coefficient_system_1 : FiniteSpanBounds.GradedCoefficientSystem

structure IntegralSchemeSpanHypotheses : Prop extends h_arg_4544 : FiniteSpanBounds.GradedSpanHypotheses where
  scheme_integrality_condition_1 : FiniteSpanBounds.ideal_character_condition

structure BombieriLangSpanBounds : Prop extends h_arg_9186 : FiniteSpanBounds.IntegralSchemeSpanHypotheses where
  bombieri_lang_height_condition_23 : FiniteSpanBounds.bombieri_lang_height_hypothesis

structure FiniteFieldIndexHypotheses : Prop extends h_arg_6524 : FiniteSpanBounds.BombieriLangSpanBounds where
  finite_span_bound_1 : FiniteSpanBounds.absolute_height_condition_12

structure SpanSystemHypotheses : Prop extends h_arg_4044 : FiniteSpanBounds.FiniteFieldIndexHypotheses where
  system : FiniteSpanBounds.System

structure AnalyticSpanHypotheses : Prop extends h_arg_3743 : FiniteSpanBounds.SpanSystemHypotheses where
  analytic_differentiability_condition_40 : FiniteSpanBounds.analytic_regularity_hypothesis_2

structure SpanPlaceBounds : Prop extends h_arg_12928 : FiniteSpanBounds.AnalyticSpanHypotheses where
  finite_span_bound : FiniteSpanBounds.absolute_value_condition

structure SpanCountingHypotheses : Prop extends h_arg_660 : FiniteSpanBounds.SpanPlaceBounds where
  counting_data : FiniteSpanBounds.Count_1

structure SpanAbsoluteValueBounds : Prop extends h_arg_4697 : FiniteSpanBounds.SpanCountingHypotheses where
  finite_span_absolute_bound : FiniteSpanBounds.number_field_absolute_condition

structure SpanPlaceHypotheses : Prop extends h_arg_13722 : FiniteSpanBounds.SpanAbsoluteValueBounds where
  number_field_abs_value_data : FiniteSpanBounds.LocalGermData

structure MatrixSpanBounds : Prop extends h_arg_11815 : FiniteSpanBounds.SpanPlaceHypotheses where
  submodule_matrix_data : FiniteSpanBounds.dedekind_ideal_inequality_condition

structure IndependentTripleSpanBounds : Prop extends h_arg_2618 : FiniteSpanBounds.MatrixSpanBounds where
  independent_triple : FiniteSpanBounds.IndependentTriple

structure EtaleSpanCharts : Prop extends h_arg_11294 : FiniteSpanBounds.IndependentTripleSpanBounds where
  singular_etale_chart : FiniteSpanBounds.CommonFormallyEtaleHypersurfaceChart

structure SpanBoxParametrization : Prop extends h_arg_13237 : FiniteSpanBounds.EtaleSpanCharts where
  box_parametrization_principle_1 : FiniteSpanBounds.box_parametrization_principle

structure FiniteSubmoduleSpanHypotheses : Prop extends h_arg_8740 : FiniteSpanBounds.SpanBoxParametrization where
  finite_span_condition_1 : FiniteSpanBounds.period_witness_condition

structure ValuativeSpanBounds : Prop extends h_arg_13704 : FiniteSpanBounds.FiniteSubmoduleSpanHypotheses where
  span_valuation_bound : FiniteSpanBounds.absolute_value_condition_87

structure PolynomialSpanHypotheses : Prop extends h_arg_9298 : FiniteSpanBounds.ValuativeSpanBounds where
  polynomial_data_7 : FiniteSpanBounds.submodule_growth_condition

structure InvariantSpanFamily : Prop extends h_arg_4330 : FiniteSpanBounds.PolynomialSpanHypotheses where
  invariant_set_family : FiniteSpanBounds.SeparatingFormFamily

structure SpanCoreHypotheses : Prop extends h_arg_4294 : FiniteSpanBounds.InvariantSpanFamily where
  core_1 : FiniteSpanBounds.Core

structure MarkedSubalgebraSpanFamily : Prop extends h_arg_916 : FiniteSpanBounds.SpanCoreHypotheses where
  marked_subalgebra_family : FiniteSpanBounds.MarkedSubalgebraFamily

structure IntermediateFieldSpanHypotheses : Prop extends h_arg_8648 : FiniteSpanBounds.MarkedSubalgebraSpanFamily where
  intermediate_field_integer_condition_6 : FiniteSpanBounds.number_field_absolute_bound_12

structure IntegralSpanHypotheses : Prop extends h_arg_11384 : FiniteSpanBounds.IntermediateFieldSpanHypotheses where
  intermediate_field_integer_bound_3 : FiniteSpanBounds.absolute_value_condition_26

structure IntermediateFieldSpanBounds : Prop extends h_arg_6195 : FiniteSpanBounds.IntegralSpanHypotheses where
  intermediate_field_integer_compatibility : FiniteSpanBounds.archimedean_bound_condition_16

structure BoundedSpanHypotheses : Prop extends h_arg_357 : FiniteSpanBounds.IntermediateFieldSpanBounds where
  bounded_data : FiniteSpanBounds.Bounded_1

structure ArithmeticSpanBounds : Prop extends h_arg_3982 : FiniteSpanBounds.BoundedSpanHypotheses where
  absolute_value_bound_3 : FiniteSpanBounds.absolute_value_comparison_condition_10

structure LogarithmicSpanHypotheses : Prop extends h_arg_8403 : FiniteSpanBounds.ArithmeticSpanBounds where
  finite_log_bound_5 : FiniteSpanBounds.absolute_value_comparison_condition_17

structure RationalScaleHypotheses : Prop extends h_arg_13018 : FiniteSpanBounds.LogarithmicSpanHypotheses where
  rational_ultrascale_1 : FiniteSpanBounds.RationalUltrascale

structure FieldPointSpanHypotheses : Prop extends h_arg_3351 : FiniteSpanBounds.RationalScaleHypotheses where
  field_point_functor : FiniteSpanBounds.FieldPointFunctor

structure FiniteAbsoluteValueBounds : Prop extends h_arg_2776 : FiniteSpanBounds.FieldPointSpanHypotheses where
  finite_abs_value_condition_2 : FiniteSpanBounds.number_field_absolute_value_condition_13

structure IdealSpanHypotheses : Prop extends h_arg_9079 : FiniteSpanBounds.FiniteAbsoluteValueBounds where
  finite_ideal_condition_3 : FiniteSpanBounds.DirectedValuationComplex

structure PrimeResidueSpanHypotheses : Prop extends h_arg_14314 : FiniteSpanBounds.IdealSpanHypotheses where
  prime_residue_condition_18 : FiniteSpanBounds.binary_value_condition_2

structure IndexedSpanHypotheses : Prop extends h_arg_2139 : FiniteSpanBounds.PrimeResidueSpanHypotheses where
  finite_index_condition_35 : FiniteSpanBounds.number_field_absolute_value_condition_8

structure EffectiveSpanHypotheses : Prop extends h_arg_5013 : FiniteSpanBounds.IndexedSpanHypotheses where
  primitive_recursive_data : FiniteSpanBounds.archimedean_place_condition_1

structure HomogeneousSpanBounds : Prop extends h_arg_4183 : FiniteSpanBounds.EffectiveSpanHypotheses where
  smooth_homogeneous_presentation : FiniteSpanBounds.SmoothHomogeneousPresentation

end w_arith.UniformTestBounds.FiniteSpanBounds
