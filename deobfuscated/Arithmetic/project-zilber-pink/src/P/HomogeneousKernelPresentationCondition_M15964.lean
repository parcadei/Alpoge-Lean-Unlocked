module
public import P.StableUnderBaseChangedEndomorphism_M52789
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial TensorProduct GradedFreeComplex

def cochain_coboundary_sq_zero : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    alternating_face_sum (alternating_face_sum c) = 0

def projective_polynomial_condition_12 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → polynomial_algebra_2 ι B),
    (FixedSupportCoefficients n c → FixedSupportCoefficients (n + 1) (alternating_face_sum c)) ∧
    (weighted_coefficient_condition μ c → weighted_coefficient_condition μ (alternating_face_sum c))

def differential_preserves_cochain_conditions : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B),
    (FixedSupportCoefficients n c → FixedSupportCoefficients n (C.graded_boundary j c)) ∧
    (weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (j + 1) m) c →
      weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction j m) (C.graded_boundary j c))

def projective_polynomial_system : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B,
      C.graded_boundary j (alternating_face_sum c) = alternating_face_sum (C.graded_boundary j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → polynomial_algebra_2 ι B, C.graded_boundary j (C.graded_boundary (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B,
      C.graded_boundary j (c + c') = C.graded_boundary j c + C.graded_boundary j c')

def projective_coordinate_condition_2 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → polynomial_algebra_2 ι B),
    alternating_face_sum (vertex_coefficient_transform vertex c) + vertex_coefficient_transform vertex (alternating_face_sum c) = c

def projective_polynomial_hypothesis_2 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n c → weighted_coefficient_condition μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    FixedSupportCoefficients (n - 1) (vertex_coefficient_transform (selected_integer_index i₀) c) ∧
      weighted_coefficient_condition μ (vertex_coefficient_transform (selected_integer_index i₀) c)

def exists_weighted_alternating_face_preimage : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n c → weighted_coefficient_condition μ c → alternating_face_sum c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, FixedSupportCoefficients (n - 1) b ∧ weighted_coefficient_condition μ b ∧ alternating_face_sum b = c

def projective_polynomial_condition_9 : Prop :=
  projective_coordinate_condition_2.{u} → projective_polynomial_hypothesis_2.{u} → exists_weighted_alternating_face_preimage.{u}

def projective_flatness_condition_1 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B),
    (∀ l, supported_on_variables J (u l)) →
    (∀ k, is_homogeneous_degree (C.polynomial_bound_of_radial_contraction j m k) (((C.diff j).map (polynomial_ring_hom ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B, (∀ l, supported_on_variables J (u' l)) ∧
      (∀ l, is_homogeneous_degree (C.polynomial_bound_of_radial_contraction (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (polynomial_ring_hom ι B)).mulVec u' = ((C.diff j).map (polynomial_ring_hom ι B)).mulVec u

def local_cycle_lifting : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ),
    C.signed_degree_admissible j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B), (∀ l, supported_on_variables J (w l)) →
    (∀ l, is_homogeneous_degree (C.polynomial_bound_of_radial_contraction (j + 1) m l) (w l)) →
    ((C.diff j).map (polynomial_ring_hom ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → polynomial_algebra_2 ι B, (∀ l, supported_on_variables J (u l)) ∧
      ((C.diff (j + 1)).map (polynomial_ring_hom ι B)).mulVec u = w

def projective_polynomial_relation : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B),
    FixedSupportCoefficients n e → weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction j m) (C.graded_boundary j e) →
    ∃ e', FixedSupportCoefficients n e' ∧ weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (j + 1) m) e' ∧
      C.graded_boundary j e' = C.graded_boundary j e

def projective_polynomial_hypothesis_1 : Prop := projective_flatness_condition_1.{u} → projective_polynomial_relation.{u}

def twisted_cochain_exactness : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j : ℕ) (d₀ : ℤ), C.signed_degree_admissible j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B), 1 ≤ n → FixedSupportCoefficients n w →
    weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (j + 1) m) w → C.graded_boundary j w = 0 →
    ∃ u, FixedSupportCoefficients n u ∧ weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction (j + 2) m) u ∧ C.graded_boundary (j + 1) u = w

def projective_coordinate_hypothesis : Prop :=
  local_cycle_lifting.{u} → projective_flatness_condition_1.{u} → twisted_cochain_exactness.{u}

def projective_relation_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.signed_degree_admissible q d₀) →
    C.integer_degree_condition (q + 1) (n + 1) m → C.integer_degree_condition q n m

def projective_polynomial_bound_1 : Prop :=
  cochain_coboundary_sq_zero.{u} → projective_polynomial_condition_12.{u} → differential_preserves_cochain_conditions.{u} → projective_polynomial_system.{u} →
    projective_polynomial_relation.{u} → twisted_cochain_exactness.{u} → exists_weighted_alternating_face_preimage.{u} → projective_relation_condition.{u}

def projective_noetherian_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.integer_degree_condition 0 n m

def projective_polynomial_hypothesis : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.integer_degree_condition 0 n m

def eventual_base_change_cochain_criterion : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.stable_under_base_changed_endomorphism φ).signed_degree_admissible j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.stable_under_base_changed_endomorphism φ).integer_degree_condition 0 n m

def projective_polynomial_property : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.local_sq_error_cutoff_estimate j d) ∧ Module.Finite B (C.local_sq_error_cutoff_estimate j d)

def projective_flatness_criterion : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.local_sq_error_cutoff_estimate j d ≃ₗ[B'] (C.stable_under_base_changed_endomorphism (algebraMap B B')).local_sq_error_cutoff_estimate j d,
    ∀ (x : C.local_sq_error_cutoff_estimate j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def eventual_exactness_criterion : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.local_sq_error_cutoff_estimate (j + 1) d, (C.diff j).mulVec v ∈ C.local_sq_error_cutoff_estimate j d) ∧
    ∀ d₀, C.signed_degree_admissible j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.local_sq_error_cutoff_estimate (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.local_sq_error_cutoff_estimate (j + 2) d, (C.diff (j + 1)).mulVec u = v

def projective_flatness_condition_2 : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def projective_polynomial_estimate : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : GradedFreeComplex ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.signed_degree_admissible j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.eventually_filtration_succ_eq d)) →
    ∀ j < k, (C.stable_under_base_changed_endomorphism (algebraMap B B')).signed_degree_admissible j d₀

def projective_polynomial_criterion_5 : Prop :=
  projective_polynomial_property.{u} → projective_flatness_criterion.{u} → eventual_exactness_criterion.{u} → projective_flatness_condition_2.{u} →
    projective_polynomial_estimate.{u}

def projective_coordinate_bound_2 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ), C.signed_degree_admissible j d₀ →
    (C.stable_under_base_changed_endomorphism (algebraMap B B')).signed_degree_admissible j d₀

def projective_flatness_condition : Prop :=
  projective_flatness_criterion.{u} → eventual_exactness_criterion.{u} → projective_coordinate_bound_2.{u}

def projective_homogeneity_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.eventually_filtration_succ_eq d, x • y = 0 → y = 0) →
    (∀ j < k, C.signed_degree_admissible j d₀) →
    ∀ j < k, (C.stable_under_base_changed_endomorphism (Ideal.Quotient.mk (Ideal.span {x}))).signed_degree_admissible j d₀

def projective_vanishing_condition : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (d : ℤ), Nonempty ((C.stable_under_base_changed_endomorphism (algebraMap B B')).eventually_filtration_succ_eq d ≃ₗ[B'] B' ⊗[B] C.eventually_filtration_succ_eq d)

def projective_coordinate_criterion : Prop :=
  projective_flatness_criterion.{u} → eventual_exactness_criterion.{u} → projective_vanishing_condition.{u}

def projective_elimination_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : GradedFreeComplex ι B)
    (d : ℤ), Module.Flat B (C.eventually_filtration_succ_eq d) →
    Module.Projective B (C.eventually_filtration_succ_eq d) ∧ Module.Finite B (C.eventually_filtration_succ_eq d)

def projective_polynomial_property_1 : Prop := projective_polynomial_property.{u} → projective_elimination_condition.{u}

def homogeneous_kernel_presentation_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (scaled_matrix_product_expansion : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = scaled_matrix_product_expansion l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def exists_twisted_complex_extension : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : GradedFreeComplex ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.signed_degree_admissible j d₀

def projective_coordinate_property : Prop := homogeneous_kernel_presentation_condition.{u} → exists_twisted_complex_extension.{u}

end w_arith.AbelianHeights_1.curve_open_pair_data
