module
public import P.TangentMinorCrossIdentity_M43764
public import P.LogNormCondition_M55717
public import P.PolynomialExtensionConclusion_M80690

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.finite_feature_condition
open NumberField Module Polynomial IntermediateField w_arith.V AbcStatement_1 Corollaries_1.Curves_1

def intermediate_field_degree_bound : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : FieldValuedPoint L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    projective_point_field_condition D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def number_field_tower_condition_14 : Prop := absolute_height_condition_2 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : Med_100 k K, 𝓑.Smooth_1 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))
    (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (h_arg_1553 : M → Finset P.L)
    (h_loc_11587 h_loc_24292 : Finset K), (∀ i, ∀ u ∈ h_arg_1553 i, u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0) → (∀ u ∈ h_loc_24292, 𝓑.D u ≠ 0) → ∃ Ξ h_arg_3910 : M → Finset P.L,
      derivation_finset_family_compatibility (P.pd ∘ Sum.inr) Ξ ∧ derivation_finset_family_compatibility (P.pd ∘ Sum.inr) h_arg_3910 ∧
      (∀ i, h_arg_1553 i ∪ (h_loc_11587 ∪ h_loc_24292).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_arg_3910 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_arg_3910 i) ∧
      ∀ i ∉ insert o (Set.range j), tangent_minor_cross_identity P j o a₀ a₁ i ∈ Ξ i

def extension_arithmetic_condition : Prop := number_field_tower_condition_14 → intermediate_field_degree_bound → log_norm_condition → ultrametric_norm_condition → ultrametric_log_bound → nonarchimedean_weighted_minor_bound →
  w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.polynomial_extension_conclusion → absolute_height_bound_3

end w_arith.tower_pairing_criterion.finite_feature_condition
