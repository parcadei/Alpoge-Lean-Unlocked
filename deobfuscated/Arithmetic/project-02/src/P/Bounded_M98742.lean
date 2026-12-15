import P.IsSubadditiveDegree_M76460
import P.FieldPointFunctor_M11548

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldProperties_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure ContinuousAutomorphismLift (E : Ext Ω F ρ r) (N : IterateUpperBound L t) (j : (Ω ≃ₐ[N.1] Ω) → SemilinearFieldEquiv Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.FunctionFieldFrameBounds L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : IterateUpperBound L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def hol_101 {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (ValuedLinearData Ω F ρ))

def continuous_dbar_norm_sq_sum : is_metric_interpolant K := exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.s)

def extension_set_of_finset : is_metric_interpolant K := (1 / 3 : ℚ) • (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • exi_113 K t)

def le_iterate_succ_of_le_cube : is_metric_interpolant K := continuous_dbar_norm_sq_sum K d + extension_set_of_finset t K E - exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def subgroup_growth_condition (n : ℤ) (z : AbsoluteValueExtensionPoint L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, place_weight_condition t E b.1 d μ ∧ sum_eq_zero_of_moments_eq_zero E.X μ n q ≤ z b

end CMFieldProperties_1

def metric_interpolation_principle (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [IsCurveFunctionField Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    TrivialPolynomialReduction Ω (algebraMap F K E.X.x) → ∀ B, SymmetricIntersectionLaws L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def ResidueDerivationData : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → CompatibleReductionLift d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → translated_coordinate_estimate C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def field_extension_type : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  TrivialPolynomialReduction Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', NormalizedDerivationPair L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def exists_larger_index : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : IterateUpperBound L t,
  ∃ (N : IterateUpperBound L t) (j : _), N₀.1 ≤ N.1 ∧ ContinuousAutomorphismLift E N j

def tower_valuation_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.FunctionFieldFrameBounds L t j → ∀ (b b' : AbsoluteValueExtensionPoint L t) n d,
  b.TranslatedFrame j.τ b' → (CommonFormallyEtaleHypersurfaceChart L t E n b'.1 d → CommonFormallyEtaleHypersurfaceChart L t E n b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j))) ∧
    ∀ z y, valuation_comparison_relation E b'.1 d z y → valuation_comparison_relation E b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j)) z y

def valued_tower_condition_2 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.FunctionFieldFrameBounds L t j → ∀ (b b' : AbsoluteValueExtensionPoint L t) n d μ 𝒱 z,
  b.TranslatedFrame j.τ b' → Count_1 t E n b'.1 d μ 𝒱 z → ∃ μ' submodule_sets, Count_1 t E n b.1 (d.image (ValuedLinearData.aeval_preserves_congruence j)) μ' submodule_sets z ∧
    ∀ (k : ℤ) q, q ≠ 0 → sum_eq_zero_of_moments_eq_zero E.X μ' k (j.σ q) = sum_eq_zero_of_moments_eq_zero E.X μ k q

def MonotoneSubadditiveFunctional : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) n d d' y, Num_100 L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ BoundedArithmeticTheta b.1 d i) → Num_100 L t E n b.1 d' y

def RationalUltrascale : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : AbsoluteValueExtensionPoint L t) n d y (c : Ω), c ≠ 0 →
  Num_100 L t E n b.1 d y → Num_100 L t E n b.1 (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) y

def Bounded_1 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : AbsoluteValueExtensionPoint L t) n d d', CommonFormallyEtaleHypersurfaceChart L t E n b₀.1 d →
  SmallRangeSequence E n d' → ∃ A : Finset Ω, ∀ (b : AbsoluteValueExtensionPoint L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', BoundedArithmeticTheta b.1 (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) (i.cont_diff_at_smul_fderiv_apply c')

def valuation_cube_identity : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, SmallRangeSequence E n d → uniform_extension_property fun b : AbsoluteValueExtensionPoint L t =>
  exists_ball_differentiable_scaled_chart b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ valuation_comparison_relation E b.1 d 0 0 ∧ (∀ v ∈ exists_ball_differentiable_scaled_chart b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  Count_1 t E n b.1 d 0 ∅ 0 ∧ ∀ V, PolynomialTraceRealization b.1 V → exists_injective_matrix_extension d V ≠ 0 ∧ exists_combined_theta_data d V ≠ 0 ∧
    exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V = exists_injective_matrix_extension d V ^ 3 * E.l.sup V.valuation

def Int_103 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : AbsoluteValueExtensionPoint L t) n d, CommonFormallyEtaleHypersurfaceChart L t E n b₀.1 d →
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => CommonFormallyEtaleHypersurfaceChart L t E n b.1 d

def PoleBoundData : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ t => ∀ (I : Type) (N : IterateUpperBound L t) (cont_diff_at_smul_fderiv_apply : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : AbsoluteValueExtensionPoint L t → Finset I → Prop) (dom : AbsoluteValueExtensionPoint L t → Finset I → I → Prop),
  (∀ i, ∃ N' : IterateUpperBound L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.TranslatedFrame γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → uniform_extension_property fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (cont_diff_at_smul_fderiv_apply c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (cont_diff_at_smul_fderiv_apply c)) (cont_diff_at_smul_fderiv_apply c' i)) → ∃ d, ∀ b, p b d

def weighted_dimension_bound_1 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : AbsoluteValueExtensionPoint L t, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralModelGeneration E.X b.1 M ∅) ∧ uniform_extension_property fun b : AbsoluteValueExtensionPoint L t =>
    ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralModelGeneration E.X b.1 M ∅ ∧ S.filtration_data_of_injective_cast = ∅ ∧ submodule_dimension_bound_of_span E.X b.1 M ∅ ξ ≤ 0

def Uniform_1 : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : AbsoluteValueExtensionPoint L t → ℝ) (ε : ℝ), Isn_100 φ →
  (∀ b, linear_form_valuation_bound L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : AbsoluteValueExtensionPoint L t → ℝ) (n : ℕ), Isn_100 y ∧ mul_volume_ball_le_lintegral_of_circle_average y ≤ mul_volume_ball_le_lintegral_of_circle_average φ + ε ∧
    ∀ b, ∃ d, Num_100 L t E n b.1 d (y b)

def absolute_value_sum_dedekind_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : AbsoluteValueExtensionPoint L t → ℝ) n, Isn_100 y →
  (∀ b, ∃ d, Num_100 L t E n b.1 d (y b)) → ∃ d, ∀ b, Num_100 L t E n b.1 d (y b)

def is_local_equation_pair : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, hol_101 L Ω s p → ∃ l : ι → L, p (∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      hol_101 L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def ideal_sequence_condition : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ exists_linear_derivation_matrix Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, SmallRangeSequence E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ exists_linear_derivation_matrix Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ exists_linear_derivation_matrix Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def branch_index_type : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : AbsoluteValueExtensionPoint L t → ℝ) (n : ℕ) d, Isn_100 z →
  (∀ b, Num_100 L t E n b.1 d (y b)) → (∀ b z', valuation_comparison_relation E b.1 d z' (y b) → z' ≤ z b) →
    hol_101 L Ω (fun i : d => i.1.g.2) (subgroup_growth_condition L t E d (n + 1) z) ∧ hol_101 L Ω (fun i : d => i.1.s) (subgroup_growth_condition L t E d n 0) ∧
      hol_101 L Ω (fun q : E.l => q.1) (subgroup_growth_condition L t E d 3 0)

def BoundedSpecialization : Prop := frame_base_change_condition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, SmallRangeSequence E n d → ∀ y : Place_1 Ω F,
  ∃ ψ : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 ψ ∧ 3 * mul_volume_ball_le_lintegral_of_circle_average ψ = 3 * affineHeight_1 L (fun i : d => i.1.s) t y + affineHeight_1 L (fun q : E.l => q.1) t y -
    E.k - 3 * affineHeight_1 L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, place_weight_condition t E b.1 d μ → ψ b ≤ μ y

def scaled_rank_bound_of_local_growth : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, SmallRangeSequence E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : AbsoluteValueExtensionPoint L t → ℝ), s ≠ 0 → exists_linear_derivation_matrix Ω s = k • E.X.K → Isn_100 z → hol_101 L Ω s (subgroup_growth_condition L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (le_iterate_succ_of_le_cube t K E d) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ s)) ≤ mul_volume_ball_le_lintegral_of_circle_average z

def bilinear_form_fiber_pairing_identities : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => bilinear_form_condition L Ω B (extension_set_of_finset t K E) ∧
  B (exi_113 K t) (exi_113 K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (exi_113 K t) (extension_set_of_finset t K E) = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2

def local_extension_condition_2 : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : witt_homogeneous_certificate L F t, C.X = E.X →
  C.mem_level_three_of_related ≤ finrank Ω⟮E.X.x⟯ F * B (extension_set_of_finset t K E) (extension_set_of_finset t K E)

def bombieri_lang_height_hypothesis : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : AbsoluteValueExtensionPoint L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : AbsoluteValueExtensionPoint L t, CommonFormallyEtaleHypersurfaceChart L t E n b.1 d) → is_bounded_subspace ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ exists_ball_differentiable_scaled_chart b.1 d) →
    EffectiveForm_1 L Ω (le_iterate_succ_of_le_cube t K E d) ∧ ∃ G, HomogeneousMonomialCircuit A A' E.κ ν (eval_sum_smul_basis d) G (continuous_dbar_norm_sq_sum K d) (extension_set_of_finset t K E) (le_iterate_succ_of_le_cube t K E d)

def polynomial_map_pair_and_map_condition : Prop := metric_interpolation_principle fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : AbsoluteValueExtensionPoint L t → ℝ) (k : ℕ), SmallRangeSequence E n d →
  Isn_100 z → EffectiveForm_1 L Ω (le_iterate_succ_of_le_cube t K E d) → hol_101 L Ω (fun i : d => i.1.g.2) (subgroup_growth_condition L t E d (n + 1) z) →
  hol_101 L Ω (fun i : d => i.1.s) (subgroup_growth_condition L t E d n 0) → hol_101 L Ω (fun q : E.l => q.1) (subgroup_growth_condition L t E d 3 0) →
    ScaleSeparationBounds_1 L t B (continuous_dbar_norm_sq_sum K d + (k : ℚ) • exi_113 K t) (extension_set_of_finset t K E) (le_iterate_succ_of_le_cube t K E d) (mul_volume_ball_le_lintegral_of_circle_average z / finrank Ω⟮E.X.x⟯ F)

def valuation_restriction_property_8 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ResidueDerivationData
def field_extension_type_of_theta_locus : Prop := NormalLevelSubgroup → field_extension_type
def valued_field_extension_condition_5 : Prop := NormalLevelSubgroup → exists_larger_index
def valuation_lifting_property_1 : Prop := NormalLevelSubgroup → tower_valuation_condition
def valuation_comparison_property_3 : Prop := NormalLevelSubgroup → valued_tower_condition_2
def valuation_extension_condition_3 : Prop := NormalLevelSubgroup → MonotoneSubadditiveFunctional
def ultrascale_valuation_submodule_condition : Prop := NormalLevelSubgroup → RationalUltrascale
def ideal_height_condition_10 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ideal_sequence_condition → Bounded_1
def place_extension_hypothesis : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ideal_sequence_condition → valuation_cube_identity
def absolute_height_comparison : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ideal_sequence_condition → valuation_cube_identity → Int_103
def pole_bound_data_of_witt_specialization : Prop := NormalLevelSubgroup → PoleBoundData
def valuation_restriction_condition_68 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → weighted_dimension_bound_1
def valued_extension_transfer : Prop := NormalLevelSubgroup → LocalDivisorSpaces → finite_variable_condition → exists_larger_index → tower_valuation_condition → valued_tower_condition_2 → weighted_dimension_bound_1 → Uniform_1
def dedekind_condition_of_valuation_restriction : Prop := NormalLevelSubgroup → exists_larger_index → tower_valuation_condition → valued_tower_condition_2 → MonotoneSubadditiveFunctional → RationalUltrascale → Bounded_1 → valuation_cube_identity → Int_103 → PoleBoundData →
  absolute_value_sum_dedekind_condition
def valuation_extension_condition_83 : Prop := is_local_equation_pair
def ideal_sequence_of_normal_level_subgroup : Prop := NormalLevelSubgroup → ideal_sequence_condition
def abstract_core_condition : Prop := NormalLevelSubgroup → exists_larger_index → valued_tower_condition_2 → valuation_cube_identity → is_local_equation_pair → ideal_sequence_condition → branch_index_type
def valuation_restriction_condition_22 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ideal_sequence_condition → BoundedSpecialization
def valuation_extension_property_2 : Prop := NormalLevelSubgroup → is_local_equation_pair → ideal_sequence_condition → BoundedSpecialization → scaled_rank_bound_of_local_growth
def valuation_tower_condition_3 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → ideal_sequence_condition → bilinear_form_fiber_pairing_identities
def differential_valuation_condition_12 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → has_valuation_lift → weighted_dimension_bound_1 → ideal_sequence_condition → bilinear_form_fiber_pairing_identities → local_extension_condition_2
def intermediate_field_condition_12 : Prop := NormalLevelSubgroup → DiscriminantErrorHypotheses → finite_fiber_dedekind_condition → ideal_sequence_condition → valuation_cube_identity → bombieri_lang_height_hypothesis
def valuation_extension_condition_118 : Prop := NormalLevelSubgroup → field_extension_type → ideal_sequence_condition → scaled_rank_bound_of_local_growth → bilinear_form_fiber_pairing_identities → local_extension_condition_2 → polynomial_map_pair_and_map_condition

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
