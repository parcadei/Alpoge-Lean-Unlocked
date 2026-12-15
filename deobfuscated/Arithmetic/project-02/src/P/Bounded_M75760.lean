import P.ExistsBoundedAnnihilatorOfAeval_M24724

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure ReductionAndAtlasHypotheses : Prop where
  k : NormalLevelSubgroup
  transcendence_basis_specialization_step : DiscriminantErrorHypotheses
  gen : finite_fiber_dedekind_condition
  submodule_reduction : ramification_index_bound_1
  prime_measure_data : is_admissible_prime_weight
  local_log_height : degree_valuation_restriction_condition
  flags : valued_subfield_condition_3
  exi_200 : diagonal_valuation_formula
  projective_valuation_criterion : exists_nonsingular_matrix
  valuation_atlas : intermediate_field_valuation_extension_condition_1
  thin : complex_realization_from_interpolation
  flag : restricted_valuation_condition_1
  intermediate_field_matrix : general_position_of_diagonal_entries
  twist : LocalDivisorSpaces
  valued_subfield_data : has_valuation_lift
  mean : PlaceAveragingData
  adapted : invariant_spanning_basis_change
  frames : valuation_subring_local_section_condition
  reduction_model : exists_frame_translation
  span : Span
  ideal : ValuedSubspaces.valuation_extension_condition
  valuation_extension_data_2 : exists_admissible_degree
  intermediate_field_place_data : small_range_analytic_section_condition
  zeros : is_unramified_extension_1
  local_valuation_data : invertible_frame_change
  exists_normal_closure_valuations : ResidueDerivationData
  closure : field_extension_type
  rep_apply_of_differential_action : exists_larger_index
  valuation_support : valued_tower_condition_2
  bounded : ValuedSubspaces.Bounded_1
  valuation_extension_data : valuation_cube_identity
  glue : PoleBoundData
  modular_coordinate_value : weighted_dimension_bound_1
  exists_quotient_derivation_det : is_local_equation_pair
  exists_linear_derivation_matrix : ideal_sequence_condition
  admissible_scale_data : bilinear_form_fiber_pairing_identities
  atlas_extension : local_extension_condition_2
  vert : polynomial_map_pair_and_map_condition

def rational_shadow_condition : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.AdjointInvariantProjector b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, ApproximateInvariantBounds b M P ω N k

def valuation_restriction_condition_70 : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, ApproximateInvariantBounds b M P ω N k →
  ∃ la, ScaleHierarchy b M P ω io la

def valuation_extension_condition_2 : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.monodromy_comparison_condition → ℕ), 0 < N → ContainsSpecialLinear_1 X M N G →
  (∀ β, k (S.adj_100 β) = k β) → (∀ β, k β ≤ N) → ContainsSpecialLinear_1 X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.monodromy_comparison_condition → F,
    (∀ β, q β = if β ∈ P ∨ S.adj_100 β ∈ P then M.par β + ε * M.par (S.adj_100 β) else 1) →
      CompatibleLocalFactors M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < valuation_exponent M (fun β => G β ^ N * q β ^ k β) i

def FiniteMeasureScaleBounds {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S)
    (P : Finset S.monodromy_comparison_condition) (G : S.monodromy_comparison_condition → F) (k : S.monodromy_comparison_condition → ℕ) : Prop := CompatibleLocalFactors M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.monodromy_comparison_condition → F, (∀ β, q β = if β ∈ P ∨ S.adj_100 β ∈ P then M.par β + ε * M.par (S.adj_100 β) else 1) →
    CompatibleLocalFactors M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < valuation_exponent M (fun β => G β * q β ^ k β) i

def FilteredValuationUnit : Prop := analytic_section_principle fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, FiniteMeasureScaleBounds M P G k →
  (∃ J : Finset F, ∀ β V, EtaleSolution M P β V → J.sup V.valuation = V.valuation (G β * indexed_univariate_polynomial M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, EtaleSolution M P β V →
    (s - if β = β₀ ∨ S.adj_100 β = β₀ then G β₀ else 0) / (G β * indexed_univariate_polynomial M P β ^ k β) ∈ V

def Lift : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, Fra_100 E M P io f lam →
  FiniteMeasureScaleBounds M P G k → ∃ Γ : Finset (GermExpressionBound F ρ), ∀ β V, EtaleSolution M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * indexed_univariate_polynomial M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β)
      (insert ((indexed_univariate_polynomial M P β ^ 2)⁻¹ • up F (exi_101 P io (1 : Fin ρ → Ω) β)) (bounded_aeval_of_common_denominator F (1 : Fin ρ → Ω)))

def valuation_extension_condition_105 : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  Fra_100 E M P io f lam → ContainsSpecialLinear_1 E.X M n G → FiniteMeasureScaleBounds M P G k → ScaleHierarchy b M P ω io la →
    ∃ d d', NormalizedValuedLinearData E.X M P τ lam G k io la d d'

def valued_extension_condition_23 : Prop := local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  Fra_100 E M P io f lam → ScaledIntegralLift E b M (t - algebraMap L Ω c) lam → NormalizedValuedFrame E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.adj_100 β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.Pol_101 β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ padic_power_estimate E d ∧
      lie_representation_of_adjoint_generation E.κ (lam β, 1) ∈ map_aeval_eq_zero_of_ker_le V (M.gen E.X β) (padic_power_estimate E d)

def extension_family_condition_1 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S →
      Finset S.monodromy_comparison_condition → Ω → ℕ → ℕ → Finset (ValuedLinearData Ω F ρ) → Finset (ValuedLinearData Ω F ρ) → Prop) : Prop :=
  local_section_indices fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', Fra_100 E M P io f lam →
    ContainsSpecialLinear_1 E.X M n G → ScaledIntegralLift E b M (t - algebraMap L Ω c) lam → 0 < N → ApproximateInvariantBounds b M P ω N k → ScaleHierarchy b M P ω io la →
      NormalizedValuedLinearData E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def valuation_tower_condition_11 : Prop := extension_family_condition_1 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => SmallRangeSequence E n d ∧ AdmissibleIntegralTuple d d ∧ AdmissibleIntegralTuple d d'

def valuation_compatibility_condition_1 : Prop := extension_family_condition_1 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, PolynomialTraceRealization b V → InvariantPairApproximation t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def weighted_genus_estimate : Prop := extension_family_condition_1 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, submodule_dimension_bound_of_span E.X b M P ω ξ ≤ y → valuation_comparison_relation E b d (∑ β ∈ P, eta_100 (b ω) ^ 2 / M.sum_nat_abs_coeff_le β) y

def has_valuation_extension : Prop := extension_family_condition_1 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, Count_1 t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, eta_100 (b ω) ^ 2 / M.sum_nat_abs_coeff_le β)

def IntegralSymplecticAffineMap : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : AbsoluteValueExtensionPoint L t) d d' y, Num_100 L t (E.exi_103 m) n N b.1 d d' y →
    Num_100 L t E n N b.1 (d.image (ValuedLinearData.exi_103 m)) (d'.image (ValuedLinearData.exi_103 m)) y

def finite_variable_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S) P ω
  N G k y, IntegralModelGeneration E.X b.1 M P → 0 < N → ContainsSpecialLinear_1 E.X M N G → ApproximateInvariantBounds b.1 M P ω N k → submodule_dimension_bound_of_span E.X b.1 M P ω ξ ≤ y →
    ∃ d d', Num_100 L t E (N * N) N b.1 d d' y

def PhasedCongruenceEquiv : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.FunctionFieldFrameBounds L t j → ∀ (b b' : AbsoluteValueExtensionPoint L t) n N d d' y,
  b.TranslatedFrame j.τ b' → Num_100 L t E n N b'.1 d d' y → Num_100 L t E n N b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j)) (d'.image (ValuedLinearData.aeval_preserves_congruence j)) y

def MonotoneSubadditiveFunctional : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) n N d d' e e' y,
  Num_100 L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ BoundedArithmeticTheta b.1 d i) → (∀ i ∈ e', valued_linear_condition b.1 d' i) →
    Num_100 L t E n N b.1 e e' y

def RationalUltrascale : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) n N d d' y (c : Ω), c ≠ 0 →
  Num_100 L t E n N b.1 d d' y → Num_100 L t E n N b.1 (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) (d'.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) y

def Int_103 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : AbsoluteValueExtensionPoint L t) n N d d', 0 < N →
  CommonFormallyEtaleHypersurfaceChart L t E n N b₀.1 d d' → uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => CommonFormallyEtaleHypersurfaceChart L t E n N b.1 d d' ∧ ValuedSubspaces.CommonFormallyEtaleHypersurfaceChart L t E n b.1 d

def Bounded_1 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : AbsoluteValueExtensionPoint L t) n N d d' e e',
  CommonFormallyEtaleHypersurfaceChart L t E n N b₀.1 d d' → CommonFormallyEtaleHypersurfaceChart L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : AbsoluteValueExtensionPoint L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', valued_linear_condition b.1 (d'.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) (i.cont_diff_at_smul_fderiv_apply c')

def Uniform_1 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : AbsoluteValueExtensionPoint L t → ℝ) (ε : ℝ), Isn_100 φ →
  (∀ b, linear_form_bound L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : AbsoluteValueExtensionPoint L t → ℝ) (n N : ℕ), 0 < N ∧ Isn_100 y ∧
    mul_volume_ball_le_lintegral_of_circle_average y ≤ mul_volume_ball_le_lintegral_of_circle_average φ + ε ∧ ∀ b, ∃ d d', Num_100 L t E n N b.1 d d' (y b)

def absolute_value_sum_dedekind_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : AbsoluteValueExtensionPoint L t → ℝ) n N, 0 < N → Isn_100 y →
  (∀ b, ∃ d d', Num_100 L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, Num_100 L t E n N b.1 d d' (y b)

def branch_index_type : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : AbsoluteValueExtensionPoint L t → ℝ) (n : ℕ) d, Isn_100 z →
  SmallRangeSequence E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ Count_1 t E n b.1 d μ 𝒱 z') →
    hol_101 L Ω (fun i : d => i.1.g.2) (subgroup_growth_condition L t E d (n + 1) z) ∧ hol_101 L Ω (fun i : d => i.1.s) (subgroup_growth_condition L t E d n 0) ∧
      hol_101 L Ω (fun q : E.l => q.1) (subgroup_growth_condition L t E d 3 0)

def bombieri_lang_height_hypothesis : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : AbsoluteValueExtensionPoint L t, CommonFormallyEtaleHypersurfaceChart L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : AbsoluteValueExtensionPoint L t → (Fin s → Ω) → ℝ≥0), is_bounded_subspace ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ exists_ball_differentiable_scaled_chart b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → finite_shift_set_for_dot_product_bound ν' κ' → EffectiveForm_1 L Ω (le_iterate_succ_of_le_cube t K E d) ∧
      ∃ P G G' Ψ, FermionicVacuumRelations A A' κ' ν' P G G' Ψ N (continuous_dbar_norm_sq_sum K d) (extension_set_of_finset t K E) ((1 / N : ℚ) • le_iterate_succ_of_le_cube t K E d)

def OrderedRootData : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), frame_index_condition (exists_multiple_of_eigenvalue_mem s)) ∧ (∀ D D' : is_metric_interpolant K, frame_index_condition D → frame_index_condition D' → frame_index_condition (D + D')) ∧
  (∀ (q : ℚ) (D : is_metric_interpolant K), 0 ≤ q → frame_index_condition D → frame_index_condition (q • D)) ∧ ∀ D : is_metric_interpolant K, ∃ D', frame_index_condition D' ∧ frame_index_condition (D' - D)

def valued_extension_estimate : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : is_metric_interpolant K), frame_index_condition (D - D₁) → frame_index_condition (D - D₂) → ∃ G : Finset W, ∀ V u u₁ finite_index_system_data, GeneralPosition_1 D V u → GeneralPosition_1 D₁ V u₁ →
    GeneralPosition_1 D₂ V finite_index_system_data → exists_kernel_vector_or_bounded_multiplier G V = map_aeval_eq_zero_of_ker_le V (u / u₁) G₁ ⊔ map_aeval_eq_zero_of_ker_le V (u / finite_index_system_data) G₂

def siegel_family_valued_extension_condition : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ A A', NormalizedDerivationPair L t x A A' → ∀ (r : ℕ) κ
  (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D CompatibleTorsionAction DefinableFormula Q, FermionicVacuumRelations A A' κ ν P G G' Ψ N D CompatibleTorsionAction DefinableFormula → frame_index_condition Q →
    frame_index_condition (D - DefinableFormula + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), HomogeneousMonomialCircuit A A' κ ν P H D' CompatibleTorsionAction DefinableFormula ∧
      Sub L Ω H H' D' (D - DefinableFormula + Q + (k : ℚ) • exi_113 K t)

def intermediate_field_valuation_condition_17 : Prop := field_tower_predicate_condition fun L Ω K _ _ _ _ _ t x => ∀ B, SymmetricIntersectionLaws L t x B → (∀ D, frame_index_condition D → bilinear_form_condition L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (GermExpressionBound K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    germ_basis_matrix_condition ε e → ArithmeticHypotheses L Ω G e M → bilinear_form_condition L Ω B (M (Fin.last r).castSucc - D + D')

def is_polynomial_degree_bound : Prop := interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => ∀ B z G' D', SymmetricIntersectionLaws L t x B →
  ScaleSeparationBounds_1 L t B (D' + DefinableFormula) CompatibleTorsionAction DefinableFormula z → bilinear_form_condition L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ con_101 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B CompatibleTorsionAction CompatibleTorsionAction ≤ weighted_subspace_height ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (exi_113 K t) CompatibleTorsionAction + 3 * z

def valued_subfield_assumption : Prop := ReductionAndAtlasHypotheses → rational_shadow_condition
def valuation_residue_condition_1 : Prop := ReductionAndAtlasHypotheses → valuation_restriction_condition_70
def ring_of_integers_condition : Prop := ReductionAndAtlasHypotheses → valuation_extension_condition_2
def valued_extension_condition_8 : Prop := ReductionAndAtlasHypotheses → FilteredValuationUnit
def lift_of_valuation_and_nonresonance : Prop := ReductionAndAtlasHypotheses → Lift
def valuation_ramification_condition_3 : Prop := ReductionAndAtlasHypotheses → FilteredValuationUnit → Lift → valuation_extension_condition_105
def valuation_degree_condition_5 : Prop := ReductionAndAtlasHypotheses → valued_extension_condition_23
def valuation_generator_condition_1 : Prop := ReductionAndAtlasHypotheses → valuation_tower_condition_11
def valuation_basis_condition_8 : Prop := ReductionAndAtlasHypotheses → valued_extension_condition_23 → valuation_compatibility_condition_1
def valuation_trace_condition_1 : Prop := ReductionAndAtlasHypotheses → weighted_genus_estimate
def intermediate_valuation_bound_7 : Prop := ReductionAndAtlasHypotheses → has_valuation_extension
def integral_symplectic_affine_map_of_normal_level : Prop := ReductionAndAtlasHypotheses → IntegralSymplecticAffineMap
def phased_congruence_of_interpolation : Prop := ReductionAndAtlasHypotheses → PhasedCongruenceEquiv
def valuation_extension_condition_3 : Prop := ReductionAndAtlasHypotheses → MonotoneSubadditiveFunctional
def ultrascale_valuation_submodule_condition : Prop := ReductionAndAtlasHypotheses → RationalUltrascale
def absolute_height_comparison : Prop := ReductionAndAtlasHypotheses → Int_103
def ideal_height_condition_10 : Prop := ReductionAndAtlasHypotheses → Bounded_1
def valued_extension_transfer : Prop := ReductionAndAtlasHypotheses → rational_shadow_condition → finite_variable_condition → PhasedCongruenceEquiv → Uniform_1
def dedekind_condition_of_valuation_restriction : Prop := ReductionAndAtlasHypotheses → PhasedCongruenceEquiv → MonotoneSubadditiveFunctional → RationalUltrascale → Int_103 → Bounded_1 → absolute_value_sum_dedekind_condition
def abstract_core_condition : Prop := ReductionAndAtlasHypotheses → branch_index_type
def intermediate_field_condition_12 : Prop := ReductionAndAtlasHypotheses → bombieri_lang_height_hypothesis
def polynomial_subfield_condition_2 : Prop := OrderedRootData
def is_sum_of_terms : Prop := valued_extension_estimate
def valued_extension_of_normal_level_subgroup : Prop := ReductionAndAtlasHypotheses → OrderedRootData → valued_extension_estimate → siegel_family_valued_extension_condition
def valuation_norm_condition_3 : Prop := ReductionAndAtlasHypotheses → intermediate_field_valuation_condition_17
def shifted_hom_congruence_condition : Prop := ReductionAndAtlasHypotheses → valuation_lifting_condition → valuation_restriction_condition_13 → intermediate_field_valuation_condition_17 → is_polynomial_degree_bound

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
