import P.AdjointGeneratingTriple_M27980
import P.ExistsContinuousPolynomialDividedDiffe_M64608

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem residual_local_mass_eq {A : DenseRationalPlaceSystem} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).compact_chart_density_gluing n = 0) :
    (A.pl q).b (Mri_100.algebraic_independent_of_adjoin_eq_top T) n = A.local_subspace_mass q T n := by
  have e : (fun a => A.local_subspace_mass q ((Mri_100.algebraic_independent_of_adjoin_eq_top T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.local_subspace_mass q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Mri_100.step_eq_top_of_nonpos T h₀, top_coeff_eq_zero_of_density_eq_zero q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Mri_100.step_indicator T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Mri_100.step_eq_bot_of_one_lt T h₁, masked_coefficient_bot q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (Mri_100.algebraic_independent_of_adjoin_eq_top T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [Mri_100.step_eq_top_of_nonpos T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [Mri_100.step_indicator T h₀ h₁]
    · simp [Mri_100.step_eq_bot_of_one_lt T h₁]
  rw [eq_step_integral_of_vanishing q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem eq_zero_of_derivation_relation {A : DenseRationalPlaceSystem} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).bound_smul 0 0 (0 : A.M.F) n
  rwa [Mri_100.scalar_action_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem adjoint_translation_identity : adjoint_translation_formula := by
  intro A d q n n' hn hn'
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := Closed_1.LatticeSubobjectRepresentation.relative_weight_sub_le_dist (T := (A.pl q).T) (A.prime_congruence_1 q T).1 n n'
    simp only [projective_residue_value, local_subspace_mass]
    rw [show d.deg T + Real.log q * (A.pl q).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds q T) n.pt.1 - (A.pl q).T.relative_subobject_weight
            (A.disjoint_average_norm_dist_bounds q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg exh_100]
    exact mul_le_mul_of_nonneg_left h exh_100
  · have h := ((A.pl q).filtration_projection_properties y 0).2.2.2.2 n n' hn hn'
    rw [eq_zero_of_derivation_relation, eq_zero_of_derivation_relation, sub_zero, sub_zero, Mri_100.valuation_zero_2] at h
    simp only [prime_local_weight_1]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg exh_100]
    exact mul_le_mul_of_nonneg_left h exh_100
  · have h := ((A.pl q).filtration_projection_properties (Mri_100.algebraic_independent_of_adjoin_eq_top S) (Mri_100.algebraic_independent_of_adjoin_eq_top T)).2.2.2.2 n ProjectiveKobayashiChain.o hn (A.pl q).map_origin_eq_zero
    rw [(A.pl q).base_value_eq_zero, (A.pl q).base_value_eq_zero, sub_zero, sub_zero, residual_local_mass_eq q S hn,
        residual_local_mass_eq q T hn] at h
    have hc : dist (Mri_100.algebraic_independent_of_adjoin_eq_top S).exists_maximal_ideal_of_valuation (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ √(Con_101.is_term_conditional_prod S T) := by
      refine (Mri_100.dist_normalize_le_of_zero (A.pl q).pairing_singleton_eq_integral _ _).trans_eq ?_
      rw [← Mri_100.dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.degree_nonneg_of_rank_zero hy
    have h₂ := (le_abs_self _).trans ((A.pl q).abs_coordinate_le_mul_dist y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ exh_100
    simp only [prime_local_weight_1]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).pairing_le_and_dist_sq_le y w).1 exh_100
    simp only [prime_local_weight_1]
    linarith

theorem adjoint_generating_triple : AdjointGeneratingTriple := by
  intro A d q n hn
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR exists_map_of_commuting_action finite_of_separating_valuations hy hz => ?_⟩
  · have hD := d.density_shift_smul c 0 (Mri_100.algebraic_independent_of_adjoin_eq_top T)
    have hb := (A.pl q).bound_smul c 0 (Mri_100.algebraic_independent_of_adjoin_eq_top T) n
    rw [Mri_100.scalar_action_zero] at hD hb
    simp only [prime_local_weight_1, projective_residue_value, hD, hb, d.residual_rank_eq_neg, residual_local_mass_eq q T hn]
    ring
  · have hy' : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
    have hz' : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) exists_map_of_commuting_action finite_of_separating_valuations hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.local_gradient_error_le one_pos exists_map_of_commuting_action finite_of_separating_valuations hy' hz' q n hn) exh_100
    have part := (d.summable_log_prime_weights one_pos exists_map_of_commuting_action finite_of_separating_valuations hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scale_expression_nonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [SubspaceDegree.profile_distance] at box
    simp only [mul_add, mul_sub] at col
    simp only [prime_local_weight_1]
    linarith

end w_arith.E.BlockNormalForm
