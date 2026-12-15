import P.PrimeSumParametersOfLogLe_M77876
import P.UniformComplexityAddBound_M24522

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition E E.RationalUltrascale E.PrimeResidueEstimates

theorem uniform_residue_bound_of_log_sum : logarithmic_cardinality_condition := by
  intro scale hL T field_tower_polynomial_criterion s m J hyp hl blo_104
  obtain ⟨local_congruence_of_intertwining⟩ := G.exponent_growth
  obtain ⟨A⟩ := nonempty_dense_rational_places local_congruence_of_intertwining
  obtain ⟨d⟩ := nonempty_subspace_degree A
  obtain ⟨-, n0, hQ, h_loc_20795⟩ := cubic_splitting_size_bounds hyp
  have shifted_commutator_sandwich_eq_zero : residue_index T.n * 530 ≠ 0 := by unfold residue_index; omega
  have mem_of_coordinate_extension : 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_loc_20795
    have h₁ : mem_sup_multiples_iff 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold mem_sup_multiples_iff; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (mem_sup_multiples_iff 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_loc_18107, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [log_count_bound, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) blo_104)
  have hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_loc_18107
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 mem_of_coordinate_extension)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := model_lifting_principles_1.finite_set_bound_5 logarithmic_bound_data T.n _ _ _ _ J t (prime_sum_parameters_of_log_le hT hK (log_le_of_power_bound n0 hT hK depth)) hQ h_loc_20795 h_loc_18107
  obtain ⟨S, num, exi_138, sizes⟩ := hL d (RealEstimates_1.uniform_box_bounds d) T.n J t _ n0 hT hK depth s₁ s₂
  exact backward_orbit_estimate ⟨num, exi_138, hQ, n0, h_loc_20795, h_loc_18107, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans blo_104)
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow shifted_commutator_sandwich_eq_zero _))

end w_arith.PrimeSumEstimates
