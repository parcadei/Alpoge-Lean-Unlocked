import P.ProjectiveGeneratorsTrdegBound_M34195
import P.FieldRangeLeOfRatiosGenerate_M49056

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)

structure LocalModelCompatibility {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization) (ε : m.κ ≃ Fin (C.r 3)) (W : LocalEvaluationField D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ scaled_measure_family.ParameterIdentities C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = IntegralValuations.common_zero_iff_of_span_eq T c
  ev : ∀ x a z, W.IntegralMatrixHypotheses (o.pr x) a z ↔ valuation_matrix_subring.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  symplectic_comparison_of_auxiliary_bounds : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def DifferentialWeierstrassCoordinates (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} (_ : ProjectiveRealization T D) (m : T.PadicComplexRealization) (_ : m.κ ≃ Fin (C.r 3)) (W : LocalEvaluationField D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (N : ℕ), (W.LocalArithmeticCompatibility H N → W.LocalArithmeticCompatibility H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, LocalModelCompatibility o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def form_zero_locus_characterization : Prop := DifferentialWeierstrassCoordinates fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.ideal_tuple_condition j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.action_mem_iff (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.ideal_tuple_condition j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, ThresholdIndexedPath M →
    admissible_weight.Sig_100 (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.ideal_tuple_condition j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def uniform_lie_comparison : Prop := DifferentialWeierstrassCoordinates fun o m ε W _ _ _ _ F => SelfAdjointLieProjection (F · |>.loc) ∧ SelfAdjointLieProjection (F · |>.den) ∧ SelfAdjointLieProjection (F · |>.pull) ∧ SelfAdjointLieProjection (F · |>.val) ∧ SelfAdjointLieProjection (F · |>.automorphy_factor_action) ∧
  SelfAdjointLieProjection (F · |>.field_tower_polynomial_criterion) ∧ SelfAdjointLieProjection (F · |>.reg) ∧ SelfAdjointLieProjection (F · |>.homogeneous_system_of_integral_extension) ∧ SelfAdjointLieProjection (F · |>.sep) ∧ SelfAdjointLieProjection (F · |>.free) ∧ SelfAdjointLieProjection (F · |>.isi_100) ∧ W.ProjectiveBoxChart o m ε.symm
def binary_lie_comparison_property : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) T (o : ProjectiveRealization T D) m, Is o 1 C 3 m → ∃ K₀ : BoundedLieFiltration, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : LocalEvaluationField D C s K) ψ l
  (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) N, LocalModelCompatibility o m ε W ψ → K₀ ≤ K → SelfAdjointLieProjection (LocalArithmeticCompatibility.act (W := W) (H := H) (N := N)) ∧ SelfAdjointLieProjection (LocalArithmeticCompatibility.exists_finite_valuation_neighborhood (W := W) (H := H) (N := N))
def root_pairing_trichotomy_2 : Prop := DifferentialWeierstrassCoordinates fun {D _ _ _ _} o m _ W _ _ _ N F => SelfAdjointLieProjection (F · |>.fin) → SelfAdjointLieProjection (F · |>.gen) → SelfAdjointLieProjection (F · |>.exists_polynomial_split_frame) ∧
  ∀ (V : ValuationSubring ℂ) M A, ThresholdIndexedPath M → V.valuation N = 1 → admissible_weight.Sig_100 (D' := D) o 1 M A → m.SplitInvariantFrame V A → W.SplitInvariantFrame V.toSubring M
def derivative_independence : Prop := DifferentialWeierstrassCoordinates fun {D _ _ _ _} o m _ W _ _ H N _ => W.LocalArithmeticCompatibility H N → ∀ p (v : PadicComplexValuation p), IntegralValuations.PairedRepresentationBounds m v.V p → ¬ p ∣ N → SelfAdjointLieProjection (GoodReductionPrime.norm_correction_le_tenth (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → admissible_weight.Sig_100 (D' := D) o 1 M A → ThresholdIndexedPath M → m.SplitInvariantFrame v.V A) → SelfAdjointLieProjection (GoodReductionPrime.norm_bound_high_imaginary (W := W) (N := N) (v := v)))
def differential_independence_3 : Prop := valuation_matrix_subring.derivation_tower_condition_1 fun {T D} o m => ∀ (C : D.LevelIndexedCoordinateFamily) ε, Is o 1 C 3 m → scaled_measure_family.ParameterIdentities C o m ε → ∀ (N : ℕ) (K₁ : BoundedLieFiltration), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : BoundedLieFiltration) (W : LocalEvaluationField D C s K) (ψ : W.F ≃+* T.F),
    scaled_measure_family.weighted_lie_basis_condition s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ LocalModelCompatibility o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.LocalArithmeticCompatibility H N₀ → W.LocalArithmeticCompatibility H N₀, SelfAdjointLieProjection (F · |>.fin) ∧ SelfAdjointLieProjection (F · |>.gen) ∧ SelfAdjointLieProjection (F · |>.local_orbit_comparison) ∧
        SelfAdjointLieProjection (F · |>.exists_unique_adic_variable_lift) ∧ SelfAdjointLieProjection (F · |>.scalar_tower_of_partial_relations) ∧ SelfAdjointLieProjection (F · |>.fr) ∧ SelfAdjointLieProjection (F · |>.analytic_at_orbit_coordinates) ∧ SelfAdjointLieProjection (F · |>.hk)
def prime_valuation_condition_9 : Prop := admissible_weight.polynomial_valuation_condition_12 → admissible_weight.valuative_polynomial_condition → admissible_weight.binary_polynomial_valuation_condition → admissible_weight.polynomial_valuation_principle_2 → admissible_weight.kernel_vector_polynomial_valuation_condition_1 → IntegralValuations.weighted_residue_transform → ValuationLinearAlgebra.intermediate_field_valuation_condition_2 → ValuationLinearAlgebra.mv_polynomial_valuation_criterion → ValuationLinearAlgebra.parametrization_local_field_condition → ValuationLinearAlgebra.repeated_block_matrix → eq_one_of_centralizer_action → valued_field_generation_condition → form_zero_locus_characterization → uniform_lie_comparison → binary_lie_comparison_property →
  root_pairing_trichotomy_2 → derivative_independence → differential_independence_3 → ∀ S, even_theta_integrality S → assemble_coefficient_data S

end finite_scale_index.extended_lie_algebra
