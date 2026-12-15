import P.DifferentialExactness_M04239
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField
open scoped NNReal Classical

def IndependentTriple {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : CartierDivisor k F) : Prop :=
  U ≤ galois_double_theta_translate k E ∧ ∀ P : Place_1 k F, ∃ u ∈ U, u ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le u = -E P

structure PairedFrameCondition {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  prime_matrix_condition_of_siegel_geometry : prime_matrix_condition_of_siegel_geometry k F = g ∧ prime_matrix_condition_of_siegel_geometry k F' = g
  exists_uniform_weight_relation : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def extension_weight_1 (b : AbsoluteValueExtensionPoint L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.exists_adjoin_coeffs_of_valuation_cover N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def exists_intermediate_field_with_indep_generators (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure SemilinearNormComparison (j : V ≃+ V') (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  mat_109 : ∃ c ∈ N.1, σ c ≠ c
  map_aeval_eq_aeval_map_of_compatible : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.TranslatedFrame σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  valuation_group_data : is_bounded_subspace ν (.span Ω (Set.range e))
  exists_bounded_rational_representation : is_adapted_family N ν e
  value : ∀ b, ∀ v ∈ exists_intermediate_field_with_indep_generators N e, ∃ c ∈ N.1, ν b v = b.1 c

def tag_map_of_disjoint_indices (j : V ≃+ V') (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (e : Fin r → V) (b : AbsoluteValueExtensionPoint L t) :
    Set (V × V') :=
  {p | p.1 ∈ exists_intermediate_field_with_indep_generators N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-extension_weight_1 N σ b)}

def paired_coordinate_norm (j : V ≃+ V') (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (e : Fin r → V) (b : AbsoluteValueExtensionPoint L t) :
    V × V' → ℝ≥0 := affine_relation_bifiltration_transfer b.1 (tag_map_of_disjoint_indices N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def weighted_equivalence_condition (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : IterateUpperBound L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (_ : AbsoluteValueExtensionPoint L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (N : IterateUpperBound L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), SemilinearNormComparison N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end w_arith.IntermediateFieldIndependence_2.Pair
