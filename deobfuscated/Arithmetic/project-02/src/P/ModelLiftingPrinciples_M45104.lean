import P.Value_M02877
import P.NumberFieldCoordinateConditions_M16871
import P.SumPullbackEqOfBilinearFormEq_M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition laurent_series_condition)
open ArithmeticProducts (alg_hom_eq_of_separable_pow laurent_subalgebra_condition ProperFlatModel Dua_100 homogeneous_system_of_integral_extension QuadraticAlgebraPresentation shift relative_characters SmoothHomogeneousFamily)

def analytic_family_extension_condition {g n k d : ℕ} (M : CyclicInvariantDivisor ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : analytic_family_type k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.toFixedPairDecomposition k a → f.1 = shift M.toFixedPairDecomposition (k + 1) a' → QuadraticAlgebraPresentation φ f u.1) ∧
    ∀ i, u.2 i = (value_1 (M.val i) (shift M.toFixedPairDecomposition k a), value_1 (M.val i) (shift M.toFixedPairDecomposition (k + 1) a'))

def meromorphic_continuation_property : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (PairedCoordinateIndices k)) ℤ, ∀ (d : ℕ) (u : GaloisEquivariantPlaneData k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def meromorphic_growth_condition : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → CyclicInvariantDivisor ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).theta_value_entry_nonvanishing ∧ (M p).card_mul_error_le = G) → (∀ q, (fun p => (M p).eval2_pderiv_sum_smul_map q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → analytic_family_type k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, analytic_family_extension_condition (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).Num_100) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def laurent_fiber_multiplicity_condition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), Dua_100 φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (homogeneous_system_of_integral_extension φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def meromorphic_extension_condition_3 : Prop := ∀ (g k : ℕ) (C : FixedPairDecomposition ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.theta_value_entry_nonvanishing →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → laurent_series_condition (k + 1) f.1 →
    ∃ φ : C.ring, laurent_series_condition k φ.1 ∧ k ≤ (homogeneous_system_of_integral_extension φ (x φ)).ncard ∧ InjOn (fun y => y f) (homogeneous_system_of_integral_extension φ (x φ))

def torus_action_condition : Prop := ∀ (g k : ℕ) (C : FixedPairDecomposition ℂ g), C.theta_value_entry_nonvanishing → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), ProperFlatModel C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (relative_characters C.ring B ∪ Z)

def analytic_extension_pair_and_window_conditions : Prop := ∀ (g n k d : ℕ) (M : CyclicInvariantDivisor ℂ g n) (a' : Fin (k + 1) → ℂ), M.theta_value_entry_nonvanishing → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : analytic_family_type k d n),
    MvPolynomial.eval a Q ≠ 0 → analytic_family_extension_condition M a a' u → u.projective_valuation_matrix_condition ∧ (u.RelatedMatrixImages ↔ M.quadruple_pair_condition) ∧ (M.quadruple_pair_condition → u.Num_100)

def analytic_continuation_condition_2 : Prop := ∀ (g n k d : ℕ) (M : ℂ → CyclicInvariantDivisor ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).theta_value_entry_nonvanishing →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → analytic_family_type k d n), MvPolynomial.eval a Q ≠ 0 →
    SmoothHomogeneousFamily (fun s => (M s).toFixedPairDecomposition) a (fun s => (u s).1) → analytic_family_extension_condition (M 0) a 0 (u 0) → analytic_family_type.analytic_curve_condition_1 u → (M 0).CoprimeTripleSequence

def matrix_family_continuity_condition : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : analytic_family_type k d n), 0 < k → ((u.eval_weighted_homogeneous_scale κ).RelatedMatrixImages ↔ u.RelatedMatrixImages) ∧
  ((u.eval_weighted_homogeneous_scale κ).Num_100 ↔ u.Num_100) ∧ ∀ (g : ℕ) (M M' : CyclicInvariantDivisor ℂ g n) Φ a a' b b', 2 * g ≤ k → M.theta_value_entry_nonvanishing → M'.theta_value_entry_nonvanishing →
    M.OrderedFamilyIso M' κ⁻¹ Φ → (M.quadruple_pair_condition ↔ M'.quadruple_pair_condition) ∧ (Φ (shift M.toFixedPairDecomposition k a) = (κ : ℂ) ^ k • shift M'.toFixedPairDecomposition k b →
      Φ (shift M.toFixedPairDecomposition (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.toFixedPairDecomposition (k + 1) b' → analytic_family_extension_condition M' b b' u →
        analytic_family_extension_condition M a a' (u.eval_weighted_homogeneous_scale κ))

def CentralComplementPair : Prop := ∀ (g n k d : ℕ) (M : ℂ → CyclicInvariantDivisor ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).eval2_pderiv_sum_smul_map p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).card_mul_error_le = (M 0).card_mul_error_le ∧ (M s).theta_value_entry_nonvanishing) → ¬ (M 0).CoprimeTripleSequence →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).quadruple_pair_condition ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → analytic_family_type k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).projective_valuation_matrix_condition ∧ ¬ analytic_family_type.analytic_curve_condition_1 u ∧ ((u 0).RelatedMatrixImages ↔ (M 0).quadruple_pair_condition) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      analytic_family_extension_condition (M s) a 0 (u s) ∧ (u s).Num_100 ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def derivation_extension_condition_1 : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → CyclicInvariantDivisor ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → analytic_family_type k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → IntegralProjectiveFamily M N e M' → ¬ (M' 0).CoprimeTripleSequence →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).theta_value_entry_nonvanishing ∧ analytic_family_extension_condition (M s) a a' (y s) ∧ (y s).Num_100 ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, analytic_family_type.IntegralProjectiveFamily y N (-e) u ∧ ((u 0).RelatedMatrixImages ↔ (M' 0).quadruple_pair_condition)

def derivation_restriction_condition : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : CyclicInvariantDivisor R g n), M.theta_value_entry_nonvanishing → M.Smooth_1 → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : analytic_family_type k d n), ρ h ≠ 0 →
    analytic_family_extension_condition (M.map ρ) (fun j => a j) (fun j => a' j) u → u.Num_100 ∧ Function.Injective fun i => (u.2 i).2

structure ArithmeticProductHypotheses : Prop where
  bounded_height_interpolation : ArithmeticProducts.Bou_101
  field_differential_condition : ArithmeticProducts.differential_field_hypothesis
  finite_coordinate_condition_8 : ArithmeticProducts.differential_field_condition
  differential_condition_2 : ArithmeticProducts.laurent_subalgebra_monic_polynomial_condition
  differential_field_condition_7 : ArithmeticProducts.quadratic_algebra_presentation_under_embedding
  differential_extension_1 : ArithmeticProducts.differential_extension_condition_3
  unit_action : ArithmeticProducts.GradedScalingLift
  intermediate_field_differential_condition : ArithmeticProducts.differential_extension_condition_6
  intermediate_field_differential_condition_2 : ArithmeticProducts.laurent_algebra_prime_power_window_criterion
  avoid : ArithmeticProducts.root_relation_place_condition
  differential_condition_1 : ArithmeticProducts.differential_field_condition_3
  filtered_independent_frame : ArithmeticProducts.CompactDomainData
  finset_integral_spec : Genus_1.projective_image_absolute_value_bound_condition
  points : ResidueMetricCompatibility

def pole_order_bound_1 : Prop := ArithmeticProductHypotheses → meromorphic_continuation_property → meromorphic_growth_condition

def meromorphic_extension_condition_1 : Prop := ArithmeticProductHypotheses → laurent_fiber_multiplicity_condition → meromorphic_extension_condition_3

def intermediate_field_derivation_condition_3 : Prop := ArithmeticProductHypotheses → torus_action_condition

def meromorphic_growth_condition_1 : Prop := ArithmeticProductHypotheses → meromorphic_growth_condition → meromorphic_extension_condition_3 → torus_action_condition → analytic_extension_pair_and_window_conditions

def meromorphic_continuation_condition_3 : Prop := ArithmeticProductHypotheses → torus_action_condition → analytic_continuation_condition_2

def prime_congruence_condition_2 : Prop := ArithmeticProductHypotheses → matrix_family_continuity_condition

def analytic_regularity_condition_12 : Prop := ArithmeticProductHypotheses → meromorphic_growth_condition → torus_action_condition → analytic_extension_pair_and_window_conditions → analytic_continuation_condition_2 → CentralComplementPair

def differential_span_condition : Prop := ArithmeticProductHypotheses → meromorphic_growth_condition → matrix_family_continuity_condition → CentralComplementPair → derivation_extension_condition_1

def derivation_compatibility_condition : Prop := ArithmeticProductHypotheses → meromorphic_continuation_property → meromorphic_growth_condition → torus_action_condition → analytic_extension_pair_and_window_conditions → derivation_restriction_condition

def field_derivation_compatibility : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → ArithmeticProductHypotheses → meromorphic_growth_condition → derivation_extension_condition_1 → derivation_restriction_condition → tower_constants_of_boundary_growth → projective_family_differential_condition

structure ModelLiftingPrinciples : Prop where
  equivariant_plane_polynomial : meromorphic_continuation_property
  finrank_quotient_eq_index : laurent_fiber_multiplicity_condition
  meromorphic_condition_1 : pole_order_bound_1
  meromorphicity : meromorphic_extension_condition_1
  valuation_growth_of_transcendental : intermediate_field_derivation_condition_3
  meromorphic_analytic_condition : meromorphic_growth_condition_1
  analyticity_1 : meromorphic_continuation_condition_3
  transport : prime_congruence_condition_2
  central : analytic_regularity_condition_12
  intermediate_field_differentiability : differential_span_condition
  differential_compatibility_2 : derivation_compatibility_condition
  continuous_ring_of_finite_data : field_derivation_compatibility

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (a : meromorphic_continuity_condition_1) (e : ArithmeticProductHypotheses) (t : tower_constants_of_boundary_growth) :
    projective_family_differential_condition := by
  have meromorphic_condition_1 := s.meromorphic_condition_1 e s.equivariant_plane_polynomial
  have meromorphicity := s.meromorphicity e s.finrank_quotient_eq_index
  have valuation_growth_of_transcendental := s.valuation_growth_of_transcendental e
  have meromorphic_analytic_condition := s.meromorphic_analytic_condition e meromorphic_condition_1 meromorphicity valuation_growth_of_transcendental
  have analyticity_1 := s.analyticity_1 e valuation_growth_of_transcendental
  have transport := s.transport e
  have central := s.central e meromorphic_condition_1 valuation_growth_of_transcendental meromorphic_analytic_condition analyticity_1
  have intermediate_field_differentiability := s.intermediate_field_differentiability e meromorphic_condition_1 transport central
  have differential_compatibility_2 := s.differential_compatibility_2 e s.equivariant_plane_polynomial meromorphic_condition_1 valuation_growth_of_transcendental meromorphic_analytic_condition
  have continuous_ring_of_finite_data := s.continuous_ring_of_finite_data l a e meromorphic_condition_1 intermediate_field_differentiability differential_compatibility_2 t
  exact continuous_ring_of_finite_data

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
