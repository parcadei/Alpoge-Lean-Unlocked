import P.ResidueBasisLifts_M35447
import P.ExistsUniversalChartOverlap_M96177

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField indexed_field_extension_principle

def ring_independence_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), admissible_valuation_frame X →
  prime_matrix_condition_of_siegel_geometry k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def intermediate_field_independence : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [IsCurveFunctionField k F]
  [IsCurveFunctionField k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def linear_disjointness_condition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), GeneratingFieldBaseChange i.toRingHom j → ∀ X : Frame Ω' F', admissible_valuation_frame X

def CommonFormallyEtaleHypersurfaceChart : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  (∀ c, algebraMap Ω F c ∈ exists_universal_chart_overlap Ω F ↔ c ∈ derivation_vanishes_on_generated_field Ω F) ∧ Submodule.span Ω (exists_universal_chart_overlap Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ exists_universal_chart_overlap Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ derivation_vanishes_on_generated_field Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def IntegralZeroSetBounds : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : exists_universal_chart_overlap Ω F →+* K),
    (∀ (c : Ω) (f : exists_universal_chart_overlap Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : exists_universal_chart_overlap Ω F, j f.1 = p f

def exponential_integrability_flag_lifting : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∃ t ∈ exists_universal_chart_overlap Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def intermediate_field_independence_condition_4 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], SubobjectReindexing Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    TrivialPolynomialReduction L t → ∀ (N : IterateUpperBound L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def relative_basis_condition : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], SubobjectReindexing Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure NormalLevelSubgroup : Prop where
  has_100 : Bou_101
  pairing : binary_polynomial_value_condition
  derive : ideal_bound_condition_2
  absolute_value_extension : place_estimate_condition
  ext : intermediate_equation_condition
  polynomial_condition_of_descent : point_preserves_bounded_nonvanishing
  ring_extension : base_change_fixed_of_residue_basis_lifts
  mat_109 : TranslatedFrame
  square : FrameFields
  algebraic_extension_condition_5 : intermediate_field_polynomial_condition_1
  descend : homogeneous_test_restricted_valuation_condition
  integral_extension_condition_24 : intermediate_field_fg_and_fixed_point_laws

def intermediate_field_independence_condition_3 : Prop := NormalLevelSubgroup → ring_independence_condition
def field_independence_condition_1 : Prop := NormalLevelSubgroup → intermediate_field_independence
def intermediate_field_independence_condition_1 : Prop := NormalLevelSubgroup → linear_disjointness_condition
def uniform_polynomial_growth : Prop := NormalLevelSubgroup → linear_disjointness_condition → CommonFormallyEtaleHypersurfaceChart
def subobject_modular_independence_condition : Prop := NormalLevelSubgroup → CommonFormallyEtaleHypersurfaceChart → IntegralZeroSetBounds
def differential_continuity_of_boundary_growth : Prop := NormalLevelSubgroup → linear_disjointness_condition → CommonFormallyEtaleHypersurfaceChart → exponential_integrability_flag_lifting
def extension_independence_condition : Prop := NormalLevelSubgroup → derivation_scalar_integrality → ring_independence_condition → intermediate_field_independence → linear_disjointness_condition → CommonFormallyEtaleHypersurfaceChart → IntegralZeroSetBounds → intermediate_field_independence_condition_4
def linear_independence_condition_9 : Prop := NormalLevelSubgroup → CommonFormallyEtaleHypersurfaceChart → exponential_integrability_flag_lifting → relative_basis_condition
def intermediate_field_independence_condition_2 : Prop := NormalLevelSubgroup → linear_disjointness_condition → CommonFormallyEtaleHypersurfaceChart → intermediate_integrality_condition_1

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
