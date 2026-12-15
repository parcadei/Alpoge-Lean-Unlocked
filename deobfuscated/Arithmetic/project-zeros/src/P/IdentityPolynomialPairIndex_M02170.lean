module

public import P.EvalValuationSubringCompatibility_M82553
public import P.GeodesicFunctionalEstimate_M56219
public import P.RepresentativeInfty_M40553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

theorem identity_polynomial_pair_index {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    eval_valuation_subring_compatibility p 1 X (fun _ => 1) (some 0) ∧ polynomial_pair_index (1 : (ZMod p)[X]) X = 1 := by
  have hl : polynomial_pair_index (1 : (ZMod p)[X]) X = 1 := local_prime_condition_of_gluing.polynomial_pair_index_one_X
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := local_prime_condition_of_gluing.residue_coordinates_representative (1 : (ZMod p)[X]) X _ (local_prime_condition_of_gluing.rational_map_one_x _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, local_prime_condition_of_gluing.finite_place_order_one_x]
  · rw [local_prime_condition_of_gluing.residue_coordinates_representative_1, local_prime_condition_of_gluing.rational_map_one_x]

theorem exists_compatible_valuation_extension {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (h_loc_7251 : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : marked_geometric_fiber), eval_valuation_subring_compatibility p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * polynomial_pair_index f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have h_loc_10212 : ∑ x ∈ projective_residues_1 p, e (projective_residue_class p x) = 2 * d + 1 := by
    rw [local_prime_condition_of_gluing.sum_projective_residue_class (p := p) (fun v => e v)]; exact hsum
  have h_lt_1321 : ∀ x ∈ projective_residues_1 p, ∀ y ∈ projective_residues_1 p, x ≠ y → d < e (projective_residue_class p x) + e (projective_residue_class p y) := by
    intro x hx y hy hxy
    refine h_loc_7251 _ _ fun h => hxy ?_
    rw [← local_prime_condition_of_gluing.projective_residue_left_inverse hx, ← local_prime_condition_of_gluing.projective_residue_left_inverse hy, h]
  obtain ⟨f, g, hcop, h_loc_18111, h_arg_12319, c, hc, hN⟩ :=
    ExtendedRiemannHypothesis_1.ring_lift_compatible.exists_integral_curve_polynomial (projective_residues_1 p) (local_prime_condition_of_gluing.card_projective_residues (p := p)) (fun x => e (projective_residue_class p x)) d h_loc_10212 h_lt_1321
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := local_prime_condition_of_gluing.exists_projective_rep_and_value (p := p) (rational_map_apply f g (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, h_loc_18111, fun v wed_100 => ?_, ?_⟩, fun v => by rw [lie_bracket_eq_zero_of_ne]; exact Nat.sub_le _ _, ?_⟩
  · rw [lie_bracket_eq_zero_of_ne] at wed_100 ⊢
    have hlt : c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) < e (projective_residue_class p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v))) := by
      rw [local_prime_condition_of_gluing.projective_residue_class_section (p := p)]; omega
    obtain ⟨com_102, h_loc_11950⟩ := (hN _ (local_prime_condition_of_gluing.eigenvalue_mem_projective_residues v)).2 hlt
    obtain ⟨h1, h2⟩ := local_prime_condition_of_gluing.residue_coordinates_representative f g _ com_102
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [local_prime_condition_of_gluing.projective_residue_class_section (p := p)] at h_loc_11950
    exact h_loc_11950
  · rw [ht, local_prime_condition_of_gluing.residue_coordinates_representative_1]
  · have hle_103 : ∑ x ∈ projective_residues_1 p, c x = ∑ v, c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) := by
      rw [← local_prime_condition_of_gluing.sum_projective_residue_class (p := p) (fun v => c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [local_prime_condition_of_gluing.projective_residue_left_inverse hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (faithful_killing_representation v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [lie_bracket_eq_zero_of_ne]; omega
    rw [hle_103] at hc
    omega

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
