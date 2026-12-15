module

public import P.FiniteMeasureScaleBounds_M03453
public import P.ScaleRootAffineRelationSystem_M49854

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueMeasures

open com_125 Ari_102 ExtendedRiemannHypothesis_1.FiniteIndexData

theorem combine_residue_le_zero {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : Inv_100 w (∀ α, ZMod (Q α))) (y : Inv_100 w (∀ α, ZMod (q α))) : Le combine_residue_families_1 ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => combine_residue_families_1 (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem affine_relation_of_le {r : ℕ} {k₀ k₁ : ℤ} {ω P : RootEnumerationCertificate} (hr : 1 ≤ r) (hP : P.AffineRelationSystem r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.AffineRelationSystem r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k eva_108 => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply eva_108
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem witt_complexity_mono_2 {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R o o' : ℝ} (h : wit_102 y R o)
    (ho : o ≤ o') : wit_102 y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem neg_mul_error_bound_mono_1 {sc : RationalUltrascale} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc k' := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem inv_scale_le_error {sc : RationalUltrascale} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem finite_measure_scale_estimate_1 {c : ℕ} {Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_arg_10194 US zc δ δ₁ o e Λ : ℝ}
    (hR : FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ) :
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.weight_coordinate_le_theta, hR.valuation_bound_of_transcendental_ratio, hR.exp_le_pow_mul_exp, hR.one_div_beta_le, hR.r_le, hR.exists_uniform_prime_thresholds, hR.threshold_le_lo, hR.threshold_le_root,
    hR.log_margin_le, hR.small_scale_le, hR.hundred_le_u_of_scale_separation, hR.log_le_log_mul_right, hR.scale_error_le_2, hR.card_le, hR.threshold_le_theta_sq, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem moment_bound_of_distinct {s δ e1 integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 κ u v h_arg_7228 reindex_sum_matrix o hle_112 h_arg_621 C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (h_lt_922 : e1 ≤ h_loc_14860) (h_le_2983 : 0 ≤ integral_polynomial_hypothesis_of_aux_conditions) (h_loc_12676 : integral_polynomial_hypothesis_of_aux_conditions ≤ h_loc_14860) (h_le_3914 : 0 ≤ eval_zero_combination_eq_sq) (h_le_2425 : eval_zero_combination_eq_sq ≤ h_loc_14860)
    (hκ : κ ≤ 2 * h_loc_14860) (hu : u ≤ h_loc_14860) (height_cons_one_le_sum : 0 ≤ v) (wed_100 : v ≤ h_loc_14860) (h_le_7752 : 0 ≤ h_arg_7228) (hrx : 0 ≤ reindex_sum_matrix) (ho : 0 ≤ o)
    (hδr : 0 ≤ hle_112) (integral_finset : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + integral_polynomial_hypothesis_of_aux_conditions + 20 * (eval_zero_combination_eq_sq + C1 * (reindex_sum_matrix * o + hle_112)) + u
        + 2 * ((h_arg_621 * h_loc_14860 + h_arg_621 * h_arg_7228) * s + h_arg_621 * h_loc_14860 + h_arg_621 * v) ≤
      (δ + (100 + 10 * |h_arg_621| + 20 * C1) * h_loc_14860 + (100 + 10 * |h_arg_621| + 20 * C1) * h_arg_7228
        + (100 + 10 * |h_arg_621| + 20 * C1) * reindex_sum_matrix * o + (100 + 10 * |h_arg_621| + 20 * C1) * hle_112 - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have h_loc_18332 : 0 ≤ h_loc_14860 := he1.trans h_lt_922
  have hA := abs_nonneg h_arg_621
  have h_loc_8987 := le_abs_self h_arg_621
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : h_arg_621 * h_loc_14860 * s ≤ |h_arg_621| * h_loc_14860 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_8987 h_loc_18332) hs0
  have f2 : h_arg_621 * h_arg_7228 * s ≤ |h_arg_621| * h_arg_7228 * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_8987 h_le_7752) hs0
  have map_ring_bifiltration_exp_mul_exp : h_arg_621 * h_loc_14860 ≤ |h_arg_621| * h_loc_14860 * s :=
    (mul_le_mul_of_nonneg_right h_loc_8987 h_loc_18332).trans (up _ (mul_nonneg hA h_loc_18332))
  have lie_bracket_matrix_intertwine : h_arg_621 * v ≤ |h_arg_621| * h_loc_14860 * s :=
    ((mul_le_mul_of_nonneg_right h_loc_8987 height_cons_one_le_sum).trans (mul_le_mul_of_nonneg_left wed_100 hA)).trans (up _ (mul_nonneg hA h_loc_18332))
  have bracket_eq_zero_of_fixed : h_loc_14860 ≤ h_loc_14860 * s := up _ h_loc_18332
  have bracket_map_of_fixed_vector : C1 * reindex_sum_matrix * o ≤ C1 * reindex_sum_matrix * o * s := up _ (mul_nonneg (mul_nonneg integral_finset hrx) ho)
  have trace_matrix_mul_vec_eq_zero : C1 * hle_112 ≤ C1 * hle_112 * s := up _ (mul_nonneg integral_finset hδr)
  have measure_bound_at_eight : e1 * s ≤ h_loc_14860 * s := mul_le_mul_of_nonneg_right h_lt_922 hs0
  have g1 : 0 ≤ C1 * h_loc_14860 * s := mul_nonneg (mul_nonneg integral_finset h_loc_18332) hs0
  have g2 : 0 ≤ |h_arg_621| * h_loc_14860 * s := mul_nonneg (mul_nonneg hA h_loc_18332) hs0
  have lift_compatibility_of_intertwining : 0 ≤ h_arg_7228 * s := mul_nonneg h_le_7752 hs0
  have level_subgroup_of_matrix_and_polynomial : 0 ≤ |h_arg_621| * h_arg_7228 * s := mul_nonneg (mul_nonneg hA h_le_7752) hs0
  have polynomial_bound_of_joint_filtration : 0 ≤ C1 * h_arg_7228 * s := mul_nonneg (mul_nonneg integral_finset h_le_7752) hs0
  have determinant_bounds_of_local_subgroups : 0 ≤ reindex_sum_matrix * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have continuous_polynomial_of_lie_reduction : 0 ≤ |h_arg_621| * reindex_sum_matrix * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have matrix_bound_of_auxiliary_estimates : 0 ≤ hle_112 * s := mul_nonneg hδr hs0
  have local_valuation_bound_holds_2 : 0 ≤ |h_arg_621| * hle_112 * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have le_add_left_1 : 0 ≤ h_loc_14860 * s := mul_nonneg h_loc_18332 hs0
  nlinarith only [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2, le_add_left_1, h_loc_12676, h_le_2425, hκ, hu, hδ]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ResidueMeasures
