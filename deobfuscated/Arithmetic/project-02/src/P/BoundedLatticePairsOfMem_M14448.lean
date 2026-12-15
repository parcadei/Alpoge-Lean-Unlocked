import P.ValuationPatchFiberLowerBound_M45712
import P.Bounded_M82706
import P.Closed_M25736
import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure NormalLevelSubgroup : Prop extends Scheme.Ari_101 where
  has_100 : IntermediateFieldIndependence_2.Bou_101
  sharp_mordell_conjecture_holds_3 : curve_base_change_condition
  exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily
  pointwise_stabilizer_1 : GeometricReductionHypotheses
  branch : SmoothCurve_1.PolynomialIdentityWitness
  local_trivialization_of_constant_fibers : BoxMeasureSpace
  algebra_condition_13 : absolute_height_hypothesis_3
  witt_absolute_value_condition : witt_homogeneous_certificate.number_field_absolute_bound_1
  embed : witt_homogeneous_certificate.intermediate_field_embeds_complex
  witt_prime_ideal_condition : witt_homogeneous_certificate.number_field_height_condition
  ring_algebra_condition_3 : sharp_mordell_conjecture_1
  SchemeConstruction : witt_homogeneous_certificate.number_field_valuation_condition_4
  dual_integrality_2 : witt_homogeneous_certificate.ded_100
  witt_scheme_condition : witt_homogeneous_certificate.ultrascale_valuation_condition
  restrict : witt_homogeneous_certificate.absolute_value_valuation_compatibility
  integral_polynomial_value : witt_homogeneous_certificate.ultrascale_arithmetic_valuation_condition
  witt_field_condition_1 : witt_homogeneous_certificate.affine_open_dedekind_model

theorem NormalLevelSubgroup.integral_factor_of_commuting_transform (k : NormalLevelSubgroup) : CurveArithmeticHypotheses := { k, k.toAri_101 with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure ReducedFiberModel {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  exists_valuation_extension_adjoin : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  der_100 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurve_1.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurve_1.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, SmoothCurve_1.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def Log_1 (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.UniformSectionFrameBounds O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def dis_101 (m : ℕ) : Set K := {φ | EquivariantDomainMap d m φ ∧ ∀ O ≠ ⊤, Log_1 d O m φ}

def Dua_100 (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, EquivariantDomainMap d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def SmoothValuationAtlas {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, ReducedFiberModel d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, SmoothCurve_1.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def cone_parameter_condition : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), SmoothValuationAtlas d B θ

def has_hilbert_growth (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), Dua_100 d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → embedding_pair_size σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, Log_1 d (exists_ball_differentiable_scaled_chart v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def relative_module_height {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (norm_bound m (embedding_error σ m s t)).toReal

def FinitePadicDifferentialData : Prop := curve_model_principle fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  AnalyticGroupCoordinatesAtOne f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (exists_algebraically_closed_lift C i U h) ∧
    ReducedFiberModel d B θ ∧ ∀ a, d (exists_algebraically_closed_lift C i U h a) = exists_algebraically_closed_lift C i U h (δ a) * θ

def finite_place_integrality_condition_1 : Prop := differential_system_condition_3 fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    cone_parameter_condition d ∧ ∀ φ, φ • exists_joint_modular_model E m (D E _ t) ∈ integral_differential_tensor_lattice C f i m ↔ φ ∈ dis_101 d m

def tensor_differentials_finrank_formula : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E), 2 ≤ C.prime_matrix_condition_of_siegel_geometry →
  finrank E (C.tensor_differentials ∅ 1) = C.prime_matrix_condition_of_siegel_geometry ∧ ∀ m ≥ 2, finrank E (C.tensor_differentials ∅ m) = (2 * m - 1) * (C.prime_matrix_condition_of_siegel_geometry - 1)

def valuation_size_bound : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve_1 E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (number_field_height_condition_5 C m h ↔ has_hilbert_growth d t m h)

def padic_subfield_valuation_condition : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, ReducedFiberModel d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    Log_1 d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def affine_chart_data : Prop := derivation_predicate_condition fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, SmoothValuationAtlas d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ dis_101 d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, ReducedFiberModel d B θ → φ ∈ dis_101 d m → φ / θ ^ m ∈ B

def exists_dual_tangent_family_1 : Prop := derivation_predicate_condition fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), Dua_100 d m s

def submodule_fg_of_finite_dimensional_containment : Prop := derivation_predicate_condition fun {E K} _ _ _ _ d _ m => cone_parameter_condition d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = dis_101 d m ∧ M.FG ∧ ∀ φ, EquivariantDomainMap d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def log_iff_mem_valuation_span : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => cone_parameter_condition d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' dis_101 d m),
    Log_1 d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' dis_101 d m)

def WeightedRingFiltration : Prop := derivation_predicate_condition fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embedding_error σ m s t (fun j => σ (c j)) = embedding_pair_size σ m (∑ j, c j • s j) t) ∧
  (∀ c, embedding_error (ComplexEmbedding.conjugate σ) m s t (star c) = embedding_error σ m s t c) ∧
    (Dua_100 d m s → InvariantBoundaryPotential m (embedding_error σ m s t))

def bounded_lattice_pairs_of_mem : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (IsFunctionField_1 L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, Log_1 d (O.comap (algebraMap E L)) m φ → Log_1 d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (Dua_100 d m s → Dua_100 d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      embedding_error τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = embedding_error (τ.comp (algebraMap E L)) m s t

def valuation_sum_condition_1 : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  has_hilbert_growth d' (algebraMap K K' t) m (finrank E L * h) → has_hilbert_growth d t m h

def number_field_local_criterion_1 : Prop := derivation_extension_principle fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => cone_parameter_condition d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = dis_101 d m → Dua_100 d m s → (∀ j, s j ∈ M) →
    has_hilbert_growth d' (algebraMap K K' t) m (finrank E L * relative_module_height M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, has_hilbert_growth d' (algebraMap K K' t) m h → finrank E L * relative_module_height M m s t ≤ h)

def integral_extension_condition_60 : Prop := NormalLevelSubgroup → Integral
def integral_valuation_implication : Prop := NormalLevelSubgroup → Integral → FinitePadicDifferentialData
def separated_basis_arithmetic_scheme_condition : Prop := NormalLevelSubgroup → Integral → SeparatingFormFamily
def number_field_place_condition_17 : Prop := NormalLevelSubgroup → Integral → FinitePadicDifferentialData → SeparatingFormFamily → affine_chart_data → finite_place_integrality_condition_1
def arithmetic_valuation_condition_16 : Prop := NormalLevelSubgroup → Integral → FinitePadicDifferentialData → SeparatingFormFamily → affine_chart_data → submodule_fg_of_finite_dimensional_containment → finite_place_integrality_condition_1 → bogomolov_miyaoka_yau_condition_1
def local_valuation_condition_27 : Prop := NormalLevelSubgroup → tensor_differentials_finrank_formula
def local_place_condition_1 : Prop := NormalLevelSubgroup → valuation_subrings_as_unit_balls → valuation_size_bound
def valuation_condition_of_normal_level_subgroup : Prop := NormalLevelSubgroup → padic_subfield_valuation_condition
def polynomial_equation_condition : Prop := NormalLevelSubgroup → valuation_subrings_as_unit_balls → padic_subfield_valuation_condition → affine_chart_data
def global_place_condition : Prop := NormalLevelSubgroup → exists_dual_tangent_family_1
def integral_ideal_condition_of_interpolation : Prop := NormalLevelSubgroup → affine_chart_data → exists_dual_tangent_family_1 → Bounded_1 → submodule_fg_of_finite_dimensional_containment
def weight_cutout_valuation_extension_condition : Prop := NormalLevelSubgroup → ideal_factorization_condition_13 → analytic_regularity_hypothesis_2 → WeightedRingFiltration
def finite_valuation_condition_19 : Prop := NormalLevelSubgroup → padic_subfield_valuation_condition → arithmetic_chart_valuation_condition → affine_chart_data → log_iff_mem_valuation_span
def valuation_height_condition : Prop := NormalLevelSubgroup → bounded_lattice_pairs_of_mem
def subring_valuation_principle : Prop := valuation_subrings_as_unit_balls → WeightedRingFiltration → bounded_lattice_pairs_of_mem → valuation_sum_condition_1
def infinite_place_condition_7 : Prop := valuation_subrings_as_unit_balls → submodule_fg_of_finite_dimensional_containment → log_iff_mem_valuation_span → sta_100 → WeightedRingFiltration → prime_divisor_bound → bounded_lattice_pairs_of_mem → number_field_local_criterion_1
def normalized_place_condition : Prop := ideal_height_condition_5
def local_height_bound : Prop := NormalLevelSubgroup → atlas_exponent_condition
def analytic_derivative_of_normal_level_subgroup : Prop := NormalLevelSubgroup → elimination_derivative_condition
def weighted_place_condition : Prop := NormalLevelSubgroup → ideal_height_condition_5 → dedekind_norm_condition_4 → ideal_factorization_condition_18
def valuation_comparison_condition_16 : Prop := NormalLevelSubgroup → Integral → FinitePadicDifferentialData → geometric_inequality_condition → FieldPointFunctor → norm_comparison_condition_1
def arithmetic_place_bound : Prop := NormalLevelSubgroup → Integral → FinitePadicDifferentialData → geometric_inequality_condition → FieldPointFunctor → elimination_derivative_condition → ideal_factorization_condition_18 → norm_comparison_condition_1 → valuation_patch_fiber_lower_bound
def number_field_valuation_condition_126 : Prop := geometric_inequality_condition → valuation_patch_fiber_lower_bound → exists_normalized_local_denominator → arithmetic_degree_condition_7

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
