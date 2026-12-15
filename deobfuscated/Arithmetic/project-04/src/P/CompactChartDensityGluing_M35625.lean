import P.InvProductPosAndLeInvMulPow_M84763
import P.PrimeQuotientSubstitutionRelations_M50856
import P.PolynomialRelationCondition_M53518

noncomputable section

open Metric Set Topology Module w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate drop_nonpos_of_zero_direction Dominates_1 SeparatingFormFamily invariant_specialization_condition eval_section_at_point eval_nested_mv_polynomial complexify_polynomial)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure DifferentialSpanningFamily (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ field_tower_derivation_property_of_uniformity (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / field_tower_derivation_property_of_uniformity (fun j => y j / y l) ∈ S

def AnalyticGroupCoordinatesAtOne (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ DifferentialSpanningFamily k y A z a

def localization_relation_of_weighted_sum_eq_zero (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def adjoin_ratios_of_span {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def exists_section_derivative_matrix (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure PolynomialReconstructionConditions (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, Dominates_1 k (w ∘ o) (w i) ∧ Dominates_1 k (w ∘ s) (w i)
  exists_chart_for_parameter_fiber : ∀ b, AnalyticGroupCoordinatesAtOne y (adjoin_ratios_of_span k w (w (s b))) (z b) (a b)

namespace PolynomialReconstructionConditions
variable {y : Fin d → K} (A : PolynomialReconstructionConditions k y n)

def coordinate_derivation (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := adjoin_ratios_of_span k A.w (A.σ b)
def compact_chart_density_gluing (b : Fin A.N) : K := exists_section_derivative_matrix A.D (A.z b)
def integral_polynomial_coefficient (b : Fin A.N) : K := A.compact_chart_density_gluing b / exists_mul_representative (A.a b) (A.z b)

def extension_values_compatible (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.compact_chart_density_gluing b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.compact_chart_density_gluing b' / A.compact_chart_density_gluing b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.integral_polynomial_coefficient b / A.integral_polynomial_coefficient b') ∈ A.ring b'

def AuxiliarySizeBounds (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.compact_chart_density_gluing b ∈ R ∧ (A.compact_chart_density_gluing b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end PolynomialReconstructionConditions

def prime_absolute_value_condition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (HasTrdeg_1 k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ exists_section_derivative_matrix D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, derivation_height D' u = c * derivation_height D u

def valuation_comparison_condition_47 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ProjectiveImageCriterion k K) → HasTrdeg_1 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : ProjectiveImageCriterion k K, ∀ b,
    Algebra.FormallySmooth k (Y.exists_chart_for_parameter_fiber b) ∧ ∀ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), DifferentialSpanningFamily k y (localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q) z a

def differential_spanning_localization_law : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ localization_relation_of_weighted_sum_eq_zero A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (localization_relation_of_weighted_sum_eq_zero A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), DifferentialSpanningFamily k y A z a → DifferentialSpanningFamily k y (localization_relation_of_weighted_sum_eq_zero A s) z a

def valuation_extension_condition_19 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → DifferentialSpanningFamily k y (localization_at_prime_1 A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ DifferentialSpanningFamily k y (localization_relation_of_weighted_sum_eq_zero A s) z a

def valuation_lifting_condition_6 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), q.asIdeal.IsMaximal → ∃ s : Y.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ P (localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, Dominates_1 k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (adjoin_ratios_of_span k w (w (s b)))

def number_field_valuation_hypothesis_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ProjectiveImageCriterion k K) → HasTrdeg_1 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (PolynomialReconstructionConditions k y n)

def valuation_comparison_condition_21 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → DifferentialSpanningFamily k y A z a → DifferentialSpanningFamily k y A z' a' →
    exists_section_derivative_matrix D z ≠ 0 ∧ exists_section_derivative_matrix D z' / exists_section_derivative_matrix D z ∈ A ∧ exists_section_derivative_matrix D z' / exists_mul_representative a' z' / (exists_section_derivative_matrix D z / exists_mul_representative a z) ∈ A

def PoleBoundData : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : PolynomialReconstructionConditions k y n), Function.Injective y → ∃ c, A.extension_values_compatible c

def JacobianSystem : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def ContainsSpecialLinear_1 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, Dominates_1 k (fun a => y a ^ e) (s * x i)

def projective_direction_relation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → DifferentialSpanningFamily k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (derivation_height D u) = O.valuation (exists_section_derivative_matrix D z / exists_mul_representative a z)

variable [Algebra k ℂ]

def TorusCoordinateRealization (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def TorusCoordinateRealization.val {R : Subalgebra k K} (s : K) (φ : TorusCoordinateRealization R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (TorusCoordinateRealization R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def TorusCoordinateRealization.exi_110 {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : TorusCoordinateRealization R) (i : ι) : ℂ := φ.val (s i)

def localized_coordinate_algebra (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def localized_boundary_flags (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ))) :
    BoundaryClosedFlags (TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) n := ⟨Ω, TorusCoordinateRealization.exi_110 ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : BoundaryClosedFlags (TorusCoordinateRealization R) n)

def derivations_preserve_ring_and_match_fderiv (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.evaluation_chart_condition O τ → ∀ ζ ∈ O,
  fderiv ℂ (TorusCoordinateRealization.val s ∘ τ) ζ (drop_nonpos_of_zero_direction j) = (τ ζ).val (D j s)

variable (R) in
def MultiplicativeMajorantFamily : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → Dominates_1 k g f →
  ∃ B : ℝ, ∀ φ : TorusCoordinateRealization R, ‖φ.val f‖ ^ 2 ≤ B * exists_bounded_radical_certificate (φ.exi_110 g)

def SubmoduleDescent : Prop := ∀ h, U.is_differentiable_function h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * exists_bounded_radical_certificate (φ.exi_110 g)) →
    Dominates_1 k g (f * s)

structure ClopenCoordinateChart (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  matrix_bound_of_analytic_bound : U.radial_contraction_and_connected
  zero_set_constant_of_card_const : IsClopen U.Ω
  proj : U.p = TorusCoordinateRealization.exi_110 ξ
  germ_control_of_bounded_norm : ∀ s ∈ R, U.is_differentiable_function (TorusCoordinateRealization.val s)
  finite_parameter_condition_1 : derivations_preserve_ring_and_match_fderiv U D
  absolute_value_extension_estimate : MultiplicativeMajorantFamily R
  submodule_descent : SubmoduleDescent U

def PolynomialReconstructionConditions.weighted_norm_mul_le {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (c : ℕ) (φ : TorusCoordinateRealization R) : ℝ :=
  Real.log (exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b)) - c * U.α φ

def PolynomialReconstructionConditions.local_series_growth {y : Fin d → K} (A : PolynomialReconstructionConditions k y n) (b : Fin A.N) (T : PowerSeriesFrobeniusLift (TorusCoordinateRealization R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.exi_110 (A.z b) ∧ T.J φ = φ.val (A.compact_chart_density_gluing b)) ∧ ∃ Φ : Space_1 n → TorusCoordinateRealization (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).exi_110 (A.z b) = ζ) ∧
      ∀ ζ ∈ T.prime_quotient_substitution_relations, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def uniform_coordinate_family_property (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → SeparatingFormFamily n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : SeparatingFormFamily n), invariant_specialization_condition ξ t Δ Z → P ξ t Δ Z

def continuous_model_condition : Prop := uniform_coordinate_family_property fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => (φ.exi_110 ξ, φ.val t)) ∧
  range (fun φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) => (φ.exi_110 ξ, φ.val t)) = Z.homogeneous_system_of_integral_extension ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S ∈ localized_coordinate_algebra ξ t Δ ∧
    ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ), φ.val (eval_section_at_point ξ t S) = eval_nested_mv_polynomial (complexify_polynomial S) (φ.exi_110 ξ, φ.val t)) ∧
  ∀ s ∈ localized_coordinate_algebra ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def localized_torus_realization_condition : Prop := uniform_coordinate_family_property fun ξ t Δ _ => (localized_boundary_flags ξ t Δ univ).radial_contraction_condition ∧
  Nonempty (TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) ∧ ∀ s ∈ localized_coordinate_algebra ξ t Δ, (localized_boundary_flags ξ t Δ univ).is_differentiable_function (TorusCoordinateRealization.val s)

def valuation_normalization_condition_1 : Prop := uniform_coordinate_family_property fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → derivations_preserve_ring_and_match_fderiv (localized_boundary_flags ξ t Δ univ) D

def valuation_compatibility_condition_10 : Prop := uniform_coordinate_family_property fun ξ t Δ _ => MultiplicativeMajorantFamily (localized_coordinate_algebra ξ t Δ)

def scaled_volume_form_integral_expansion : Prop := uniform_coordinate_family_property fun ξ t Δ _ => ∀ Ω, IsClopen Ω → SubmoduleDescent (localized_boundary_flags ξ t Δ Ω)

def exists_clopen_chart_over_subalgebra : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (ProjectiveImageCriterion k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n), ClopenCoordinateChart U ξ D ∧ ∀ i, u i ∈ R

def coordinate_closed_embedding_and_range : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization A → ι → ℂ) ∧
    range (TorusCoordinateRealization.exi_110 x : TorusCoordinateRealization A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def torus_coordinates_local_homeomorph : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → AnalyticGroupCoordinatesAtOne y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (TorusCoordinateRealization.exi_110 z : TorusCoordinateRealization A → Space_1 n)

def valuation_descent_condition_3 : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → Space_1 n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → Space_1 n) (r : Fin N → ℝ) (Φ : Fin N → Space_1 n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def valuation_restriction_condition_75 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (TorusCoordinateRealization R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : TorusCoordinateRealization A → TorusCoordinateRealization R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.exi_110 z) H ≠ 0} ∧
    ∀ φ : TorusCoordinateRealization A, MvPolynomial.eval (φ.exi_110 z) H ≠ 0 → ∀ ψ : TorusCoordinateRealization R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def AuxiliaryPolynomialData : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), ClopenCoordinateChart U ξ D → (∀ i, z i ∈ R) →
  exists_section_derivative_matrix D z ≠ 0 → (exists_section_derivative_matrix D z)⁻¹ ∈ R → U.Indep (fun i => TorusCoordinateRealization.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.has_unit_multiplier V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.exi_110 z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.exi_110 z ∧ J φ = φ.val (exists_section_derivative_matrix D z)

def uniform_flag_reconstruction (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, PolynomialReconstructionConditions k y n → BoundaryClosedFlags (TorusCoordinateRealization R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : PolynomialReconstructionConditions k y n)
    (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.extension_values_compatible c → A.AuxiliarySizeBounds R →
      ClopenCoordinateChart U A.coordinate_derivation A.D → P A U c

def valuation_extension_condition_14 : Prop := uniform_flag_reconstruction fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → PowerSeriesFrobeniusLift _ _),
  field_coordinate_relations U T ∧ ∀ γ, A.local_series_growth (b γ) (T γ)

def smooth_atlas_of_local_series_growth : Prop := uniform_flag_reconstruction fun {_ _} _ _ _ _ {_ _ y _} A U c => U.boundary_flag_compatible (TorusCoordinateRealization.exi_110 y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → PowerSeriesFrobeniusLift _ _), field_coordinate_relations U T → (∀ γ, A.local_series_growth (b γ) (T γ)) →
    SmoothValuationAtlas U (TorusCoordinateRealization.exi_110 y) (A.weighted_norm_mul_le U c) T (fun γ => TorusCoordinateRealization.val (A.σ (b γ))) (A.a ∘ b) c

def homogeneous_expansion_after_coordinate_mul : Prop := uniform_flag_reconstruction fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.EffectiveForm_1 (A.weighted_norm_mul_le U c - exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.integral_polynomial_coefficient b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
