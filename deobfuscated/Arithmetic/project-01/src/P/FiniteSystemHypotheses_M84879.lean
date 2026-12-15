import P.MeasureEstimateOfContinuousGraph_M74162
import P.ExistsBoundAfterMatrixMap_M35410

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open AbelianSetting_1 Module Matrix CategoryTheory MonObj
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure FiniteSystemHypotheses : Prop where
  exists_kernel_vector_or_bounded_multiplier : filtration_even_theta_condition
  num : finite_fiber_closure
  lie_102 : intermediate_field_valuation_extension_property
  bas : field_valuation_condition_2
  exists_bounded_conjugate_fields : power_series_valuation_hypothesis
  exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1
  cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis
  exists_spanning_field_generators : parametric_polynomial_field_continuity
  geometric_field_of_polynomial_conditions : geometric_field_condition_1
  up : SubobjectUltraproduct
  geometric_field_of_intermediate_field_polynomial : geometric_field_hypothesis
  compatible_correspondences_of_level : geometric_field_property
  res : analytic_map_differential_bound
  eve_101 : analytic_derivative_condition_10
  tendsto_div_zero_of_mul_lt_denominator : arithmetic_geometry_condition_9
  torsion_arithmetic_model_condition : arithmetic_model_condition_2
  torsion_number_field_geometry : number_field_geometry_property
  tsub : arithmetic_geometry_hypothesis_1
  torsion_points_arithmetic_scheme_condition : arithmetic_scheme_condition_3
  has_rational_point_of_cm_field_properties : has_rational_point_1

theorem universal_finite_lift_shift {K : Ground_1} {A : AbelianVariety_1 K} {g} (Φ : DifferentialGeneratingSystem A g) (u) : UniversalFiniteLift (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.exists_intertwining_endomorphism n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.exists_intertwining_endomorphism n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace FiniteSystemHypotheses
variable (o : FiniteSystemHypotheses) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem lie_word_functional_of_card_bound {K : Ground_1} [NumberField K] (A B : AbelianVariety_1 K) (e : Algebraic_1 →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.relative_dimension_eq_one ≤ g) (b : B.relative_dimension_eq_one ≤ g) {Φ : DifferentialGeneratingSystem A A.relative_dimension_eq_one} {Φ' : DifferentialGeneratingSystem B B.relative_dimension_eq_one} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : Equ_100) (r : ThetaLevelHypotheses k →* compatible_group_actions K) (c : _), BasedComparisonFamily e r ∧ theta_endomorphism_condition c ∧ EquivariantLevelComparison Φ.L Φ'.L r c (exists_uniform_valuation_bound_of_is_algebraic 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.compatible_correspondences_of_level K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.compatible_correspondences_of_level K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, scaled_product_le, c, hc⟩ := o.exists_bounded_conjugate_fields k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.cont_diff_and_polynomial_of_linear_generators K
  refine ⟨k, r, c, hr, hc, (o.exists_kernel_vector_or_bounded_multiplier _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.exists_spanning_field_generators K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.exists_spanning_field_generators K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.exists_spanning_field_generators K A B e _ _ Φ Φ' p p') (o.exists_spanning_field_generators K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (scaled_product_le.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem large_degree_power_bounds (h : exists_uniform_valuation_bound_of_is_algebraic 99 R d ≤ bound g d) : exists_uniform_valuation_bound_of_is_algebraic 61 R d ≤ bound g d ∧ exists_uniform_valuation_bound_of_is_algebraic 1 R (exists_uniform_valuation_bound_of_is_algebraic 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end FiniteSystemHypotheses

theorem projective_specialization_bound {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem torsion_growth_of_finite_system (o : FiniteSystemHypotheses) : torsion_growth_condition := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.large_degree_power_bounds s (h d d₀)
  have q := FiniteSystemHypotheses.le s
  obtain ⟨S, c, m⟩ := projective_specialization_bound (S := {O | Order (exists_uniform_valuation_bound_of_is_algebraic 61 R d) O ∧ IsSaturated_1 O.toAddSubgroup})
    (o.lie_102 (Fin g ⊕ Fin g) R (exists_uniform_valuation_bound_of_is_algebraic 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.eve_101 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.exists_homogeneous_of_bounded_polynomial K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.lie_word_functional_of_card_bound s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.tendsto_div_zero_of_mul_lt_denominator _ _ _ _ _ _ v O (universal_finite_lift_shift Φ u) (o.geometric_field_of_intermediate_field_polynomial K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.tendsto_div_zero_of_mul_lt_denominator _ _ _ A.toGrp _ _ v' O' Φ.exists_intertwining_endomorphism (o.geometric_field_of_polynomial_conditions K A A e _ _ Φ Φ p p) b₃⟩

theorem torsion_bound_of_finite_system (o : FiniteSystemHypotheses) : torsion_bound_property := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.large_degree_power_bounds s (h d d₀)
  have q := FiniteSystemHypotheses.le s
  obtain ⟨S, c, m⟩ := projective_specialization_bound (o.lie_102 (Fin g ⊕ Fin g) R (exists_uniform_valuation_bound_of_is_algebraic 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => ApproximateRootTranslations.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.eve_101 K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.exists_homogeneous_of_bounded_polynomial K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.lie_word_functional_of_card_bound s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.con_105
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem torsion_conjecture_of_theta_and_analytic_bounds (o : FiniteSystemHypotheses) : torsion_conjecture := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.large_degree_power_bounds s (h d (finrank_pos.trans_le l))
  have q := FiniteSystemHypotheses.le s
  obtain ⟨e, -⟩ := (o.eve_101 K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.exists_homogeneous_of_bounded_polynomial K A A e
  obtain ⟨Φ', p'⟩ := o.exists_homogeneous_of_bounded_polynomial K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.lie_word_functional_of_card_bound s A B e l a b p p'
  have w : exists_uniform_valuation_bound_of_is_algebraic 61 R d ^ card (NumberFieldEmbeddings_1.polynomial_map_family_condition A.relative_dimension_eq_one) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.geometric_field_of_polynomial_conditions K A B e _ _ Φ Φ' p p'
  have D₀ := o.geometric_field_of_polynomial_conditions K A A e _ _ Φ Φ p p
  have T := o.torsion_points_arithmetic_scheme_condition K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.torsion_arithmetic_model_condition _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.exists_intertwining_endomorphism Φ'.exists_intertwining_endomorphism D w (P.iso ⊤),
    o.torsion_arithmetic_model_condition _ _ _ _ _ _ _ _ _ _ _ (universal_finite_lift_shift Φ u) (universal_finite_lift_shift Φ' u') (o.geometric_field_of_intermediate_field_polynomial K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.torsion_number_field_geometry K A B _ _ Φ Φ' _).1 D P'.canonical_height_bound_1, o.tsub K A A _ Φ _ D₀ P'.sub P'.linear_dependence_of_minpoly_degree_bound, (o.torsion_number_field_geometry K A B _ _ Φ Φ' _).2 D₀ P'.prime_degree_bounds_map_cast_int_matrix,
    T, o.has_rational_point_of_cm_field_properties K A A Φ _ T⟩

end TorsionPoints_1
