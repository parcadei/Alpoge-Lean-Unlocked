module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial

structure HomogeneousPrimeIdeal (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] HomogeneousPrimeIdeal.isPrime

namespace HomogeneousPrimeIdeal

variable {k : Type} [Field k] (V : HomogeneousPrimeIdeal k)

abbrev bombieri_lang_data : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def exists_geometric_bound_of_generators (i : Fin (V.M + 1)) : V.bombieri_lang_data :=
  algebraMap _ V.bombieri_lang_data (Ideal.Quotient.mk V.ideal (X i))

noncomputable def coordinate_field_of_two_families : IntermediateField k V.bombieri_lang_data :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j}

def DifferentialGenericPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def bombieri_field_condition (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.DifferentialGenericPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.coordinate_field_of_two_families :=
  charZero_of_injective_algebraMap (algebraMap k V.coordinate_field_of_two_families).injective

end HomogeneousPrimeIdeal

structure ProjectiveImageCriterion (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  integral_comparison_eq : IntermediateField.adjoin k (Set.range x) = ⊤

namespace ProjectiveImageCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K)

def exists_chart_for_parameter_fiber (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def localRing_1 (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) : Set K :=
  {y | ∃ s : Y.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.exists_chart_for_parameter_fiber b}

def bombieri_lang_conjecture_14 : Prop :=
  ∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def FiberwisePrimePresentation (n : ℕ) : Prop :=
  Y.bombieri_lang_conjecture_14 ∧ ∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.localRing_1 b q) ∧ ∀ z ∈ Y.localRing_1 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.localRing_1 b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end ProjectiveImageCriterion

section AffineRatioCover

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def localization_at_prime_1 (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def subalgebra_dimension_condition (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ localization_at_prime_1 A q) ∧
        ∀ z ∈ localization_at_prime_1 A q, ∃ c : Fin n → K, (∀ i, c i ∈ localization_at_prime_1 A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end AffineRatioCover

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD_1 (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm_1 (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn_1 (n m : ℕ) (S : Set K) (ω : PluriForm_1 k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD_1 k n (z a e) : PluriForm_1 k K n m)

variable (K) in
def HasTrdeg_1 (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial_1 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios_1 (n m : ℕ) (ω : Fin (n + 1) → PluriForm_1 k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType_1 (n : ℕ) : Prop :=
  HasTrdeg_1 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm_1 k K n m), IndependentRatios_1 k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial_1 k n O → IsRegularOn_1 k n m (O : Set K) (ω i)

variable {k} in
def ProjectiveImageCriterion.projective_image_condition_at_index (Y : ProjectiveImageCriterion k K) (n : ℕ) : Prop :=
  HasTrdeg_1 k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm_1 k K n m), IndependentRatios_1 k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), IsRegularOn_1 k n m (Y.localRing_1 b q) (ω i)

end w_arith.V.SchemeSetting_1
