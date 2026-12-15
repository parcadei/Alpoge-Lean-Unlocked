import P.RationalBoxApproximation_M48317
set_option autoImplicit false

namespace CanonicalHeights_1.Poly
open Module

structure MatrixImplicationChain : Prop where
  exists_period_isogeny_data_1 : ideal_factorization_condition_1
  exists_independent_descent : TorsionPoints_1.torsion_conjecture
  den : graded_vanishing_filtration_height_bound
  integral_coordinate_specialization : encard_small_points_le_of_torsion
  reduction_of_canonical_height_hypotheses : dedekind_field_hypothesis_7
  height_estimate_of_dual_data : dedekind_field_criterion
  canonical_heights_of_neron_data : filtered_model_lift_of_affine_height_bounds
  canonical_height_property : dedekind_field_estimate_4
  num : ackermann_growth_inequalities
  can : small_integral_dedekind_field_condition
  lie_102 : intermediate_field_valuation_extension_property
  reg : independent_multiples_small_span_bound

variable (o : MatrixImplicationChain)
include o

theorem number_field_specialization_condition_holds : lang_silverman_conjecture_1 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.exists_period_isogeny_data_1 K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have power_growth_estimate_of_le_pow := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have polynomial_bound_by_sixth_power : exists_uniform_bound_of_small_sq_integral A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [exists_uniform_bound_of_small_sq_integral, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left power_growth_estimate_of_le_pow 3))
    (Nat.mul_le_mul_left _ power_growth_estimate_of_le_pow)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have exi_122 : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.reduction_of_canonical_height_hypotheses K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 polynomial_bound_by_sixth_power) (by positivity))
  have F := o.height_estimate_of_dual_data K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have mem_subfield_of_algebraic_sequence : a * t ≤ a * (a * t) := by nlinarith
  have triple_sub_one_mul_eq_zero : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have h_loc_20248 : a ≤ a * (a * t) := by nlinarith
  exact (o.canonical_heights_of_neron_data K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem valuation_bound_of_relation : base_change_lang_silverman_height_condition := fun K _ A m c g P G => number_field_specialization_condition_holds o K A m c g _ <|
  o.canonical_height_property K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.iff_exists_bounded_block_data P))) G

theorem exists_sign_labeling (K : Ground_1) [NumberField K] (A) (m) (c : ProjectiveCoordinateCover (K := K) A m) : admissible_support_index c.height_1 :=
  (o.exists_period_isogeny_data_1 K A m c).elim fun s => (o.can K A m c s).1

theorem bounded_specialization_1 : BoundedSpecialization := fun K _ A m c => by
  have q := (exists_sign_labeling o K A m c).2
  obtain ⟨u, v⟩ := o.lie_102 _ c.iff_exists_bounded_block_data _ q (o.integral_coordinate_specialization o.exists_independent_descent K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem derivation_preserves_tate_valuation_ring : uniform_lang_silverman := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.iff_exists_bounded_block_data _ r P (exists_sign_labeling o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (bounded_specialization_1 o K A m c).1 l
  exact ⟨u, fun g G => (o.canonical_heights_of_neron_data K A _ _).1 b (number_field_specialization_condition_holds o K A m c g t
    (o.canonical_height_property K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end CanonicalHeights_1.Poly
