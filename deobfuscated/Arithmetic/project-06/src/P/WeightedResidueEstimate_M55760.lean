import P.AdmissibleScale_M54950

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace weighted_residue_bound_2

theorem sum_min_shift_div_pow (k : ℕ) : ∑ v : Fin (k + 2), (equivariant_prime_family_bound v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [equivariant_prime_family_bound, Fin.val_succ]
  ring

end weighted_residue_bound_2

theorem weighted_residue_estimate_1 : weighted_residue_bound_2 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_le_6526 h_loc_679
  have ok := hs.ok
  obtain ⟨C', rfl, height_bound_scaled_monomial⟩ := w_arith.Pri_100.eventually_exists_rat_combination (C₀ := 10) hA le_rfl 1 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have height_bound_scaled_monomial := w_arith.Pri_100.eventually_iff_affine_relations.1 height_bound_scaled_monomial s ok
  have hw := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_number_field_approximation s ok
  have h_loc_9582 := w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.aeval_bind_of_aeval_eq 8 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s ok
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_scale_bounds s ok
  rw [pow_one] at h_loc_9582
  have hlo : 0 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := by linarith [hw.lower_scale_ge]
  have e : (scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam : ℝ) = lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := Real.coe_toNNReal _ hlo
  have blo_104 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_loc_10644⟩ := height_bound_scaled_monomial U.y₁ U.y₂ _ _ _ _ U.left_is_rat U.right_is_rat (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (w_arith.Pri_100.hom_200 s + 1 + (w_arith.Pri_100.hom_200 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (exists_balanced_sum_decomposition (w_arith.Pri_100.hom_200 s) + 2), ∃ u, A.type_a_weight_parity_condition u ∧ scale_radius_condition u 1 R ∧
      d.D u ≤ equivariant_prime_family_bound v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (equivariant_prime_family_bound v • c • w) ≤ 2 ∧ |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 := by
    intro v
    have wed_100 : (equivariant_prime_family_bound v : ℝ) ≤ 1 := by unfold equivariant_prime_family_bound; split_ifs <;> norm_num
    obtain ⟨u, fin, relation_term_weight, hD, mab_100, mean⟩ := (hz.smul hA (equivariant_prime_family_bound v)).modular_transition hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (w_arith.Pri_100.hom_200 s + 1 + (w_arith.Pri_100.hom_200 s + 1) + 1) := by positivity
        nlinarith [(equivariant_prime_family_bound v).2])
    exact ⟨u, fin, relation_term_weight, hD, by simpa using mab_100, by simpa using mean⟩
  choose u fin relation_term_weight hD mab_100 mean using round
  have h_loc_21451 : ∀ v, (equivariant_prime_family_bound v • U.g v • c • w).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun v => by
    rw [Mri_100.residue_weight_eq_succ, (smul_preserves_invariants _ _).2, hz.mean, mul_zero]
  have h_loc_19040 : ∀ v, dist (U.g v • u v) (equivariant_prime_family_bound v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (equivariant_prime_family_bound v), _root_.dist_smul]
    exact mab_100 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, isi_100 (c • w), ?_, fun v => ⟨(fin v).aeval_preserves_congruence _,
    scale_radius_one_iff.1 ((filtration_conditions_smul (U.g v)).2 (relation_term_weight v)), by rw [(smul_preserves_invariants _ _).2]; exact mean v, by rw [isi_100, isi_100, ← _root_.dist_smul (U.g v) (c • w) 0, pri_109], h_loc_19040 v,
    (dist_normalize_le_of_zero (paired_integrals_unit A) _ (h_loc_21451 v)).1.trans (h_loc_19040 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.degree_invariant_of_weight_parity _ (fin v)
      _ ≤ ∑ v, (equivariant_prime_family_bound v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, weighted_residue_bound_2.sum_min_shift_div_pow, e, lie_word_functional_of_graph_condition]
        push_cast
        ring
  · have hti : lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * s.inu_100 1 ≤ 1 := by
      rw [Sc.inu_100, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.iterate_upper_bound_add.eve_100 U.lift₂).eve_100 h_loc_10644).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [map_to_residue_field_smul]
    refine polynomial_point_condition.scaled_pair_sum_estimate (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.location U.local_data (fun E E' hE hle_121 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [polynomial_point_condition.scaled_pair_sum, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_pair_add, DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_translate_scaled_sum _ _ ((𝒮 p).exi_102 ((𝒮 p).T.EquivariantPeriodMap j 1 E))
      ((𝒮 p).exi_102 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hle_121]

end w_arith.E.PrimeResidueEstimates
