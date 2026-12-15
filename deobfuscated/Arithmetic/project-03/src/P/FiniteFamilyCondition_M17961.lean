module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex

def alternating_face_sum_coefficient_laws : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → polynomial_algebra_2 ι B),
    (FixedSupportCoefficients n c → FixedSupportCoefficients (n + 1) (alternating_face_sum c)) ∧
    (weighted_coefficient_condition μ c → weighted_coefficient_condition μ (alternating_face_sum c))

def alternating_face_vertex_homotopy_identity : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → polynomial_algebra_2 ι B),
    alternating_face_sum (vertex_coefficient_transform vertex c) + vertex_coefficient_transform vertex (alternating_face_sum c) = c

def vertex_transform_support_and_weight_condition : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n c → weighted_coefficient_condition μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    FixedSupportCoefficients (n - 1) (vertex_coefficient_transform (selected_integer_index i₀) c) ∧
      weighted_coefficient_condition μ (vertex_coefficient_transform (selected_integer_index i₀) c)

def finite_family_condition_4 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n c → weighted_coefficient_condition μ c → alternating_face_sum c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, FixedSupportCoefficients (n - 1) b ∧ weighted_coefficient_condition μ b ∧ alternating_face_sum b = c

def finite_index_condition_62 : Prop :=
  alternating_face_vertex_homotopy_identity.{u} → vertex_transform_support_and_weight_condition.{u} → finite_family_condition_4.{u}

def finite_configuration_condition_6 : Prop :=
  cochain_coboundary_sq_zero.{u} → alternating_face_sum_coefficient_laws.{u} → differential_preserves_cochain_conditions.{u} → projective_polynomial_system.{u} →
    projective_polynomial_relation.{u} → twisted_cochain_exactness.{u} → finite_family_condition_4.{u} → projective_relation_condition.{u}

end w_arith.AbelianHeights_1.curve_open_pair_data
