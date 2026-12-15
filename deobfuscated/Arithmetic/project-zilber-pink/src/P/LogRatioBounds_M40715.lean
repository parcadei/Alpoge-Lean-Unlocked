import Mathlib
import P.BallSubsetUpperHalfPlane_M23527
import P.ExponentialTermDominance_M19961
import P.WeierstrassLogCondition_M88524
import P.EllipticDifferentialIndependence_M61465
import P.ExistsUniformJetBound_M81923

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteFamily_2

open Metric EllipticFunctionArithmetic.A.FiniteCombinatorics

theorem log_ratio_bounds (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (hlt_103 : 0 < η) (h_le_3447 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ hlt_103]; linarith
  have h_loc_24685 : Y / η = Y * (1 / η) := by ring
  have h_loc_9582 : 4 * Y ≤ Y / η := by rw [h_loc_24685]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [h_loc_24685]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have coefficient_norm_4 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ hlt_103]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg coefficient_norm_4, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [h_loc_24685]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem finite_matrix_exponent_estimate {D C1 inv_smul_labelled_row_array E ℓ has_prescribed_valuation_weights_1 Λ lL prime_exponent commute_of_commute_padic_limit hypersurface_coefficient_family prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c2 BinaryPolynomial_1 is_admissible_complex_vector preserves_product_and_polynomial G : ℝ} (hD : 0 ≤ D) (h_le_389 : 0 ≤ has_prescribed_valuation_weights_1)
    (h_le_3902 : 0 ≤ Λ) (h_le_3539 : Λ ≤ D * has_prescribed_valuation_weights_1 * ℓ) (h_le_7047 : 2 ≤ ℓ) (h_loc_6123 : 0 ≤ C1 + 1) (h_le_4100 : 0 ≤ lL)
    (h_loc_18130 : lL ≤ C1 * ℓ) (nor_101 : c2 ≤ BinaryPolynomial_1) (h_loc_14917 : 0 ≤ c2) (hcz : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero = hypersurface_coefficient_family) (h_loc_2587 : hypersurface_coefficient_family ≤ inv_smul_labelled_row_array)
    (h_diff : 0 ≤ hypersurface_coefficient_family) (h_loc_8746 : is_admissible_complex_vector ≤ preserves_product_and_polynomial) (h_le_2577 : 0 ≤ is_admissible_complex_vector) (hG : G ≤ E * has_prescribed_valuation_weights_1) (hne_106 : 0 ≤ G)
    (h_le_6454 : prime_exponent / commute_of_commute_padic_limit + 2 ≤ 3 * ℓ) (h_mem_1528 : 0 ≤ prime_exponent / commute_of_commute_padic_limit + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero * (4 * Λ) +
      hypersurface_coefficient_family * (prime_exponent / commute_of_commute_padic_limit + 2) * is_admissible_complex_vector * G ≤
      ((C1 + 1) * D + BinaryPolynomial_1 * (C1 + 1) * D + 2 * inv_smul_labelled_row_array * D + 2 * inv_smul_labelled_row_array * preserves_product_and_polynomial * E) * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have h_le_4184 : lL / Real.pi ≤ lL := div_le_self h_le_4100 (by linarith)
  have h_le_455 : lL / (2 * Real.pi) ≤ lL := div_le_self h_le_4100 (by linarith)
  have h_le_5477 : 0 ≤ inv_smul_labelled_row_array := h_diff.trans h_loc_2587
  have h_le_487 : 0 ≤ D * has_prescribed_valuation_weights_1 := mul_nonneg hD h_le_389
  have h_le_1259 : 0 ≤ (C1 + 1) * ℓ := mul_nonneg h_loc_6123 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg h_le_4100 (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * has_prescribed_valuation_weights_1 * ℓ) := mul_le_mul hm1 h_le_3539 h_le_3902 h_le_1259
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ BinaryPolynomial_1 * (C1 + 1) * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * has_prescribed_valuation_weights_1 * ℓ) := mul_le_mul hm h_le_3539 h_le_3902 h_le_1259
    calc _ ≤ BinaryPolynomial_1 * (((C1 + 1) * ℓ) * (D * has_prescribed_valuation_weights_1 * ℓ)) :=
          mul_le_mul nor_101 this (by positivity) (h_loc_14917.trans nor_101)
      _ = _ := by ring
  have matrix_submodule_bound_combined : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero * (4 * Λ) ≤ 2 * inv_smul_labelled_row_array * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * has_prescribed_valuation_weights_1 * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 h_le_487
      nlinarith
    calc _ ≤ inv_smul_labelled_row_array * (2 * (D * has_prescribed_valuation_weights_1 * ℓ ^ 2)) := mul_le_mul h_loc_2587 this (by positivity) h_le_5477
      _ = _ := by ring
  have integral_base_of_positive_level : hypersurface_coefficient_family * (prime_exponent / commute_of_commute_padic_limit + 2) * is_admissible_complex_vector * G ≤ 2 * inv_smul_labelled_row_array * preserves_product_and_polynomial * E * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by
    have h_loc_3647 : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ inv_smul_labelled_row_array * (2 * ℓ ^ 2) * preserves_product_and_polynomial * (E * has_prescribed_valuation_weights_1) := by
          refine mul_le_mul ?_ hG hne_106 (mul_nonneg (mul_nonneg h_le_5477 (by positivity)) (h_le_2577.trans h_loc_8746))
          refine mul_le_mul ?_ h_loc_8746 h_le_2577 (mul_nonneg h_le_5477 (by positivity))
          exact mul_le_mul h_loc_2587 (h_le_6454.trans h_loc_3647) h_mem_1528 h_le_5477
      _ = _ := by ring
  have : ((C1 + 1) * D + BinaryPolynomial_1 * (C1 + 1) * D + 2 * inv_smul_labelled_row_array * D + 2 * inv_smul_labelled_row_array * preserves_product_and_polynomial * E) * has_prescribed_valuation_weights_1 * ℓ ^ 2 =
      (C1 + 1) * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 + BinaryPolynomial_1 * (C1 + 1) * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 + 2 * inv_smul_labelled_row_array * D * has_prescribed_valuation_weights_1 * ℓ ^ 2 +
        2 * inv_smul_labelled_row_array * preserves_product_and_polynomial * E * has_prescribed_valuation_weights_1 * ℓ ^ 2 := by ring
  linarith

end EllipticFunctionArithmetic.A.FiniteFamily_2

namespace EllipticFunctionArithmetic.A

open Metric EllipticFunctionArithmetic.A.FiniteCombinatorics EllipticFunctionArithmetic.A.FiniteFamily_2

set_option maxHeartbeats 400000 in
theorem finite_derivative_bound_of_sublevel (abv_100 : local_analytic_sublevel_bound_1) (h7 : derivative_rank_condition_1) : independent_differentials_criterion := by
  intro N δ g m p hg
  classical
  obtain ⟨K, differential_continuity_condition_35, h_le_3236, hT⟩ := elliptic_differential_condition N δ g hg
  obtain ⟨D, hD, h_loc_6021⟩ := finite_family_analytic_sublevel_bound abv_100 h7 N δ g m p hg
  set A : ℝ := max 4 ((differential_continuity_condition_35 + K) * m * (δ + 1) * 2 ^ δ) with h_arg_14139
  have matrix_differential_eq : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with integral_finset
  set inv_smul_labelled_row_array : ℝ := 1 + p * m * (K + 1) * δ with h_exists_100
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * inv_smul_labelled_row_array * D + 2 * inv_smul_labelled_row_array * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι blo_104 hc eva_108 hr0 hr1 hlt_103 h_le_3447 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with h_loc_21268
  obtain ⟨h_le_7047, h_arg_7960, h_le_7062, h_arg_8107, h_le_4100, h_loc_18130⟩ := log_ratio_bounds Y η A δ hY hlt_103 h_le_3447 matrix_differential_eq
  set ℓ := Real.log (Y / η) with h_arg_12439
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have h_le_7100 : η * L = A * (Y + 2) ^ (2 * δ) := by rw [h_loc_21268]; field_simp
  have exponential_coordinates : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [h_loc_21268, le_div_iff₀ hlt_103]
    linarith
  have h_le_2755 : (differential_continuity_condition_35 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [h_le_7100]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, weighted_derivative_table K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, eva_108⟩ := eva_108 a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := weighted_derivative_estimate elliptic_differential_independence_1 g c w r η L differential_continuity_condition_35 Y m hr0 hlt_103.le exponential_coordinates h_le_3236 (by linarith) blo_104 h_le_2755
    (fun a α => (hT (w a α)).1) hne' hc
  have analytic_polynomial_condition_of_special_linear : ∀ a l, 0 ≤ auxiliary_coefficient_bound K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (polynomial_family_relation K) := fun x y h => Fin.ext (by simpa [polynomial_family_relation] using h)
  have hA2 := fun a => weierstrass_log_condition_2 (Fin (K + 1)) (auxiliary_coefficient_bound K g w a) (polynomial_family_relation K) L (analytic_polynomial_condition_of_special_linear a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, AuxiliaryPolynomialBounds c r η (U t) M) →
      AuxiliaryPolynomialBounds c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := elliptic_finite_family_property ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine auxiliary_polynomial_bounds_mono_1 c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have h_loc_17021 := h_loc_6021 ι J c w r η hι blo_104 hc eva_108 hr0 hr1 hlt_103 h_le_3447
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := h_loc_17021 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => auxiliary_polynomial_bounds_mono_1 c r η (h_loc_17021 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg h_le_4100 hπ.le)]))
  have h3 := hfin {z // z ∈ finite_weighted_values K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => auxiliary_polynomial_bounds_mono_1 c r η (h_loc_17021 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have szp_100 := auxiliary_polynomial_bounds_union c r η (auxiliary_polynomial_bounds_union c r η (auxiliary_polynomial_bounds_union c r η h1 h2) h3) hH
  refine auxiliary_polynomial_bounds_mono_1 c r η szp_100 ?_ ?_
  ·
    rintro u ⟨hR, h_mem_1021⟩
    have h_le_4084 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖eval_product_coeff_relation u‖ ≤ 1
    · by_cases hg' : ∀ a, Num_100 (auxiliary_coefficient_bound K g w a) (polynomial_family_relation K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ finite_weighted_values K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, h_mem_1021, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, h_loc_568, coordinate_height_bound_one⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, h_loc_568⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [norm_q_param_1] at hq
      have exh_100 := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at exh_100
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have h_le_389 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have h_le_3539 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left h_le_7062 (by positivity)
    have h_le_3902 : 0 ≤ Λ := by rw [hΛ]; positivity
    have h_le_4184 : Real.log L / Real.pi ≤ Real.log L := div_le_self h_le_4100 (by linarith [Real.pi_gt_three])
    have h_le_455 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self h_le_4100 (by linarith [Real.pi_gt_three])
    have h_loc_2587 : ((finite_weighted_values K g w).card : ℝ) ≤ inv_smul_labelled_row_array := by
      have hn : (finite_weighted_values K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold finite_weighted_values
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (auxiliary_coefficient_polynomial K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (nat_degree_coeff_polynomial_le _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (blo_104 a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [h_exists_100]
      exact_mod_cast hn
    have h_diff : (0 : ℝ) ≤ (finite_weighted_values K g w).card := by positivity
    have h_le_5477 : 0 ≤ inv_smul_labelled_row_array := h_diff.trans h_loc_2587
    have nor_101 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have h_loc_8746 : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have h_loc_3535 : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have h_loc_5194 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_le_6454 : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have h_loc_5346 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left h_loc_5194 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h_loc_6123 : 0 ≤ C1 + 1 := by rw [integral_finset]; linarith [matrix_differential_eq, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact finite_matrix_exponent_estimate hD h_le_389 h_le_3902 h_le_3539 h_le_7047 h_loc_6123 h_le_4100 h_loc_18130 nor_101 (by positivity) (by rw [Fintype.card_coe]) h_loc_2587
      h_diff h_loc_8746 (by positivity) h_loc_3535 (by positivity) h_le_6454
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end EllipticFunctionArithmetic.A
