import P.SubmoduleLimitModel_M79422
import P.HeightTransfer_M94682
import P.IsDedekindOrder_M64888
import P.ExistsSimultaneousValuationWitness_M89388
import P.ExistsRightInverseMinorBound_M91915

noncomputable section

set_option linter.unusedVariables false

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1 ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.IntegralZeroSetBounds
open ValuedFieldExtensions_5.RingExpr (valuation_constant valuation_scale exists_finite_valuation_neighborhood)
open scoped Classical

structure AnalyticAlgebraicHypotheses : Prop where
  defs : PredicateClosureAxioms
  homogeneous_term_weight : AnalyticGraphCriterion
  intermediate_polynomial_spec : polynomial_generation_condition_8
  frobenius_filtration_independence_bound : intermediate_field_polynomial_condition_8
  form : submodule_model_field_polynomial_condition
  energy_gap_le_perturbed_norm_sq : plane_relation_degree_and_genus_bounds
  cont_diff_and_polynomial_of_linear_generators : BivariateEncodingLaws
  fn : TranscendentalParameterRules
  pl : TranscendentalSectionHypotheses
  cur : ComplexFieldSelection
  alg : PolynomialPullbackAxioms
  mon : RationalSpanRules
  trop : PolynomialBoundPullback
  height : absolute_valuation_compatibility_2
  clear : chart_good_locus
  transfer : HeightTransfer_1

structure ReductionAndAtlasHypotheses : Prop where
  exists_map_of_projective_relations : NormalLevelSubgroup
  homogeneous_ideal_dependence : finite_support_field_condition
  val : Val.EquivariantRadialContraction
  place : valued_extension_condition.AbsoluteValueExtensionLaws
  term : RingExpr.EquivariantRadialContraction
  eventually_transfer_to_alg_closed_fields : IntegralZeroSetBounds.EquivariantRadialContraction

instance : Pol_100 ValuativeRankOneBounds := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ProjectiveImageCriterion {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def frame_coordinate_bound (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : Place_1 k K, y.finrank_le_sum_local_contributions 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev branch_index_type (g n₀ n₁ : ℕ) : Type := Σ w : homogeneous_elimination_estimate n₀ n₁, Fin (dim g w)

structure BoundedCurveFrames (Γ : AnalyticLocalSection) (C : ∀ π, Γ.X π → ComplexFieldWithCoordinates) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : TranscendentalParameter Γ C
  x : compatible_field_section Γ C fun π x => (X π x).x
  card : SublatticeShiftAndTailConditions s
  homogeneous_system_of_integral_extension : parameterized_family_condition Γ (fun π => Fin (s π)) b

structure ProjectiveModelCriteria : Prop where
  model {Γ : AnalyticLocalSection} {C} {n : Γ.P → ℕ} {a} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions n → parameterized_family_condition Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    matrix_abs_value Γ fun π x => ProjectiveImageCriterion (a π x) (C π x).z
  branch {Γ C X s b} : BoundedCurveFrames Γ C X s b → matrix_abs_value Γ fun π x => PolynomialIdentityWitness (X π x) (b π x)
  exact {Γ : AnalyticLocalSection} {C X s b} {N : Γ.P → ℕ} : BoundedCurveFrames Γ C X s b → SublatticeShiftAndTailConditions N → matrix_abs_value Γ fun π x => frame_coordinate_bound (N π) (X π x) (b π x)
  eq_zero_of_grid_vanishing {Γ : AnalyticLocalSection} {C X s b} {L M : Γ.P → ℕ} {Q} : BoundedCurveFrames Γ C X s b → SublatticeShiftAndTailConditions L → SublatticeShiftAndTailConditions M →
    place_family_condition_1 Γ C (fun π => Fin (M π)) Q → matrix_abs_value Γ fun π x => Set.range (Q π x) = eq_zero_of_grid_vanishing (X π x) (b π x) (L π)
  exists_integral_tuple_of_valuation_bound {Γ : AnalyticLocalSection} {C X s b} {w L : Γ.P → ℕ} : BoundedCurveFrames Γ C X s b → SublatticeShiftAndTailConditions L →
    matrix_abs_value Γ fun π x => InvariantPairApproximation (X π x) (s π) (w π) (L π)
  basis {Γ : AnalyticLocalSection} {C X s b} {w r : Γ.P → ℕ} {f} : BoundedCurveFrames Γ C X s b → SublatticeShiftAndTailConditions w → SublatticeShiftAndTailConditions r →
    coordinate_family_compatible Γ C (fun π => Fin (r π)) f → matrix_abs_value Γ fun π x => Dua_100 (X π x) (w π) (f π x)
  pair {Γ : AnalyticLocalSection} {C X s b u φ} : BoundedCurveFrames Γ C X s b → parameterized_family_condition Γ (fun π => Fin (s π)) u → compatible_field_section Γ C φ →
    (∀ π x, PolynomialIdentityWitness (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → scalar_family_condition Γ fun π x => exi_114 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : AnalyticLocalSection} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    BoundedCurveFrames Γ C X s b → SublatticeShiftAndTailConditions g → SublatticeShiftAndTailConditions n₀ → SublatticeShiftAndTailConditions n₁ → SublatticeShiftAndTailConditions N →
    (coordinate_family_compatible Γ C (fun π => branch_index_type (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      matrix_abs_value Γ fun π x => FunctionFieldFrameBounds (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  bounded_parameter_frame_relation {Γ : AnalyticLocalSection} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (branch_index_type (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : TranscendentalParameter Γ C → SublatticeShiftAndTailConditions s →
    parameterized_family_condition Γ (fun π => Fin (s π)) b → SublatticeShiftAndTailConditions g → SublatticeShiftAndTailConditions n₀ → SublatticeShiftAndTailConditions n₁ → SublatticeShiftAndTailConditions N → (∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.transcendental_second_coordinate C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.transcendental_second_coordinate C π x).K),
      (compatible_field_section Γ' (ρ.transcendental_second_coordinate C) fun π x => (X π x).x) → (coordinate_family_compatible Γ' (ρ.transcendental_second_coordinate C)
        (fun π => branch_index_type (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, FunctionFieldFrameBounds (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.transcendental_second_coordinate C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → matrix_abs_value Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      matrix_abs_value Γ fun π x => ∃ X e, FunctionFieldFrameBounds (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  matrix_abs_value_polynomial_direction {Γ : AnalyticLocalSection} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : SublatticeShiftAndTailConditions s → SublatticeShiftAndTailConditions r → SublatticeShiftAndTailConditions n' → SublatticeShiftAndTailConditions a →
    (∀ π j, primrec_homogeneous_vanishing_bound (p π j) ≤ a π) → parameterized_family_condition Γ (fun π => Fin (s π)) b →
    (parameterized_family_condition Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → matrix_abs_value Γ fun π x => polynomial_direction_condition (p π) (b π x) (u π x)

def rational_exponent_condition : Prop := tower_pairing_criterion fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | frame_coordinate_bound N X b}.Countable ∧ ∀ b : Fin s → k, {f : branch_index_type g n₀ n₁ → K |
      ∃ e, FunctionFieldFrameBounds g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def polynomial_descent_condition_5 : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) base_field) (g n n₀ n₁ N : ℕ), SmoothCurve_1.QuadraticAlgebraPresentation n z G → prime_matrix_condition_of_siegel_geometry base_field K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field)
    (e : ∀ w, Fin (dim g w) → K), frame_coordinate_bound N X b ∧ FunctionFieldFrameBounds g n₀ n₁ N N z X b e

def intermediate_field_condition_16 : Prop := Val.frame_uniformity fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * finrank_adjoin_le_card_of_galois_labels X,
  ∃ Q : Fin M → Place_1 k K, Set.range Q = eq_zero_of_grid_vanishing X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (z : Fin 2 → K) (X : Frame base_field K),
  adjoin base_field (Set.range z) = ⊤ → ∃ (σ : base_field →+* ℂ) (C : ComplexFieldWithCoordinates) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : Place_1 base_field K → Place_1 ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    TwoPointTestFunction (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    PlaceSpecialization (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → base_field), ProjectiveImageCriterion a z → ProjectiveImageCriterion (σ ∘ a) C.z ∧ C.PolynomialGrowthFiltration (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → base_field), frame_coordinate_bound N X b → frame_coordinate_bound N X' (σ ∘ b)

def projective_image_intermediate_field_condition : Prop := ∀ (P : Type) [Pol_100 P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : supported_on (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, supported_on (V π) → J π → ℝ), SublatticeShiftAndTailConditions r → subgroup_growth_condition J →
  (uniform_family_property (fun π => Fin (r π) × J π) fun _ _ ρ j => NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (uniform_family_property J fun _ _ ρ j => Mat_100 (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (Mat_100 V fun π τ => valuation_constant τ.v (A π τ) (ω π τ)) ∧ (Mat_100 V fun π τ => valuation_scale τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : supported_on (V π)), Fin (r π) → τ.k, supported_family_condition V (fun π => Fin (r π)) p →
        Mat_100 V fun π τ => exists_finite_valuation_neighborhood τ.v (A π τ) (ω π τ) (p π τ)

def rational_adjoint_span_of_weights : Prop := ∀ (P : Type) [Pol_100 P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), SublatticeShiftAndTailConditions s → SublatticeShiftAndTailConditions w →
    Mat_100 V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def height_constant_four_point_inequality : Prop := ∀ (P : Type) [Pol_100 P] (V : P → Type) (S : P → ValuativeRankOneBounds) (z : ∀ π, FiniteScaleParameters (V π) (S π)) (J : P → ℕ),
  SublatticeShiftAndTailConditions S → SublatticeShiftAndTailConditions J → EvenFourPointInequality V fun π τ => ((z π).map τ.φ).absolute_height_constant (J π) τ.v

def adjoin_polynomial_condition_1 : Prop := ∀ (P : Type) [Pol_100 P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, wit_100.SignedPairingIdentities.RootEnumerationCertificate (V π) (g π) (s π) (M π)), SublatticeShiftAndTailConditions g → SublatticeShiftAndTailConditions s → SublatticeShiftAndTailConditions M →
    (EvenFourPointInequality V fun π τ => ((z π).map τ.φ).log_106 τ.v) ∧ (EvenFourPointInequality V fun π τ => ((z π).map τ.φ).logarithmic_constant_1 τ.v) ∧
      EvenFourPointInequality V fun π τ => ((z π).map τ.φ).exists_common_coordinate_indexing τ.v

def intermediate_polynomial_criterion_2 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → ProjectiveModelCriteria
def ring_structure_condition : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → rational_exponent_condition
def intermediate_field_polynomial_condition_67 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → ProjectiveModelCriteria → Lift → polynomial_descent_condition_5
def polynomial_extension_condition_3 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → intermediate_field_condition_16
def lift_of_valuation_and_nonresonance : Prop := ReductionAndAtlasHypotheses → Lift
def intermediate_field_bounds_of_pullback_and_span : Prop := PolynomialPullbackAxioms → RationalSpanRules → projective_image_intermediate_field_condition ∧ rational_adjoint_span_of_weights
def intermediate_polynomial_bound_4 : Prop := PolynomialPullbackAxioms → RationalSpanRules → PolynomialBoundPullback → projective_image_intermediate_field_condition → rational_adjoint_span_of_weights → height_constant_four_point_inequality
def intermediate_polynomial_condition_26 : Prop := PolynomialPullbackAxioms → RationalSpanRules → PolynomialBoundPullback → projective_image_intermediate_field_condition → rational_adjoint_span_of_weights → adjoin_polynomial_condition_1
def intermediate_field_polynomial_condition_6 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → ProjectiveModelCriteria → rational_exponent_condition → polynomial_descent_condition_5 → intermediate_field_condition_16 → Lift → projective_image_intermediate_field_condition → rational_adjoint_span_of_weights → Data_1.has_finite_residue_fields
def polynomial_descent_condition_16 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → valuation_and_linear_form_conditions → lower_bound_of_linear_form_bounds → ProjectiveModelCriteria → rational_exponent_condition → intermediate_field_condition_16 → Lift → height_constant_four_point_inequality →
  Data_1.AdmissibleScale.is_dedekind_order
def polynomial_extension_condition_50 : Prop := ReductionAndAtlasHypotheses → AnalyticAlgebraicHypotheses → trace_bound_valuation_extension_condition → wit_100.witt_minpoly_parameter_inequality → wit_100.wronskian_product_span_inclusion → wit_100.sta_100 → ProjectiveModelCriteria → rational_exponent_condition → intermediate_field_condition_16 → Lift →
  adjoin_polynomial_condition_1 → Data_1.has_finite_residue_fields → wit_100.weighted_sum_le_height_error

end w_arith.EffectiveForm_1
