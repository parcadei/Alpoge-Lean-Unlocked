import P.SmoothTransitionChainRule_M87777

open scoped NNReal
open Filter Topology
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 MetricCone Had_100

private theorem maximal_ideal_add {L : Type*} [CompleteValuedLattice L] (u w : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ w.exists_maximal_ideal_of_valuation =
    (u ⊞₂ w).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem quadratic_deficit_bound {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (hle_103 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (uniform_point_valuation_bound : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have lie_103 : 0 < N := by linarith
  have exc_101 : 0 ≤ 1 / N := by positivity
  have mem_base_of_mem_dvr_localizations : 1 / N ≤ 1 := by rw [div_le_one lie_103]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have h_loc_19869 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have h_le_890 : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have analytic_norm_bound_eq : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h_le_890 h_loc_19869 2
  have polynomial_differentiation : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left polynomial_differentiation hs
    have h2 := mul_le_mul_of_nonneg_left hb2 exc_101
    have h3 := mul_le_mul_of_nonneg_left analytic_norm_bound_eq (mul_nonneg exc_101 hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem abs_b_sub_le (y : Mri_100 𝔏) (n n' : v.T.toCommensurableSublatticeFamily.X) : |v.b y n - v.b y n'| ≤
    isi_100 y.exists_maximal_ideal_of_valuation * dist n n' :=
  (v.filtration_projection_properties y y).2.2.1.modular_entry_lipschitz_1 n n'

theorem integral_estimate_le_maximal (x Θ : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)) (v.exists_fixed_tripotent_of_idempotent x) ≤ isi_100 Θ.exists_maximal_ideal_of_valuation := by
  refine ((v.filtration_projection_properties _ _).1).trans_eq ?_
  rw [← maximal_ideal_add, dist_comm, dist_add_right_1]

theorem block_comparison_bound (x Θ T : Mri_100 𝔏) :
    v.b T (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * (v.b Θ (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation)) ≤
      v.b T (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)) := by
  set r := isi_100 Θ.exists_maximal_ideal_of_valuation with h_arg_1849
  set c := v.b Θ (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation
  have hc : 0 ≤ c := by
    have := (v.pairing_le_and_dist_sq_le Θ x).1
    rw [matrix_family_pairing_comm] at this
    linarith
  have adj_101 : 0 ≤ isi_100 T.exists_maximal_ideal_of_valuation := dist_nonneg
  have hsq : 0 ≤ isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c) := mul_nonneg adj_101 (Real.sqrt_nonneg _)
  have hei_103 := integral_estimate_le_maximal v x Θ
  have h_loc_17290 := abs_b_sub_le v T (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)) (v.exists_fixed_tripotent_of_idempotent x)
  have h_loc_541 := abs_bilinear_form_le_1 T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation
  rw [← h_arg_1849] at hei_103 h_loc_541
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at hei_103 h_loc_541
    have h0 : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)) (v.exists_fixed_tripotent_of_idempotent x) = 0 := le_antisymm hei_103 dist_nonneg
    rw [h0, mul_zero] at h_loc_17290
    rw [mul_zero] at h_loc_541
    have := abs_le.1 h_loc_17290
    have := abs_le.1 h_loc_541
    linarith
  set K := v.b T (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c) - K / N ≤ v.b T (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)) := by
    intro N hN hle_103
    have lie_103 : (0 : ℝ) < N := by linarith
    set p₀ := v.exists_fixed_tripotent_of_idempotent x
    set p₁ := v.exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ)
    set residue_comparison_coordinate_transform := v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (N : ℝ≥0) • Θ)
    have h_loc_1465 : (x ⊞₂ (N : ℝ≥0) • Θ).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ (N : ℝ≥0) • Θ.exists_maximal_ideal_of_valuation := by
      rw [← maximal_ideal_add, Mri_100.filtration_value_smul]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one lie_103]; exact hN⟩
    set m := exists_iterate_stable_prime_subset p₀ residue_comparison_coordinate_transform (1 / N)
    have h_le_3777 : dist p₁ residue_comparison_coordinate_transform ≤ (N - 1) * r := by
      refine ((v.filtration_projection_properties _ _).1).trans ?_
      rw [h_loc_1465, ← maximal_ideal_add]
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      have difference_eq_sum_self_pairings : dist Θ.exists_maximal_ideal_of_valuation ((N : ℝ≥0) • Θ.exists_maximal_ideal_of_valuation) = isi_100 Θ.exists_maximal_ideal_of_valuation * ((N : ℝ) - 1) := by
        have h := curve_growth_condition_smul Θ.exists_maximal_ideal_of_valuation 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, difference_eq_sum_self_pairings, mul_comm]
    have h_le_7624 : matrix_family_bilinear_form Θ.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + N * r ^ 2 ≤ v.b Θ residue_comparison_coordinate_transform := by
      refine le_trans ?_ (v.pairing_le_and_dist_sq_le Θ _).1
      rw [h_loc_1465]
      refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
      rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, NNReal.coe_natCast]
    have h_le_4111 : N * r ^ 2 - c ≤ r * dist p₀ residue_comparison_coordinate_transform := by
      have := abs_le.1 (abs_b_sub_le v Θ residue_comparison_coordinate_transform p₀)
      rw [matrix_family_pairing_comm] at h_le_7624
      rw [dist_comm]
      linarith
    have cn := dist_sq_geodesic_le p₀ residue_comparison_coordinate_transform p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine quadratic_deficit_bound hr hc hN hle_103 dist_nonneg ?_ dist_nonneg h_le_3777 h_le_4111 cn
      exact hei_103
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have labelled_row_relation := v.busemann_function_condition T p₀ residue_comparison_coordinate_transform (1 / N) ht
    have h_le_5949 : matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + N * matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation ≤ v.b T residue_comparison_coordinate_transform := by
      refine le_trans ?_ (v.pairing_le_and_dist_sq_le T _).1
      rw [h_loc_1465]
      refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
      rw [matrix_family_bilinear_form_smul_right, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_b_sub_le v T m p₁)
    have h_le_4108 : isi_100 T.exists_maximal_ideal_of_valuation * dist m p₁ ≤ isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' adj_101
    have h_le_1146 : 1 / N * (matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + N * matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation) ≤ 1 / N * v.b T residue_comparison_coordinate_transform :=
      mul_le_mul_of_nonneg_left h_le_5949 ht.1
    have e1 : 1 / N * (matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + N * matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation) =
        matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation / N + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation / N := by
      simp only [K]; ring
    rw [e1] at h_le_1146
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end Place_1

theorem extension_with_witnesses : extend_with_witnesses := fun A q x Θ T => block_comparison_bound (A.pl q) x Θ T

end w_arith.E.BlockNormalForm
