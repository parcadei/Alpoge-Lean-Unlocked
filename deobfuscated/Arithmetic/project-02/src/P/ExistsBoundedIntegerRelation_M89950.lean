import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_estimate_of_growth

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem exists_element_of_exponent_one (b : AbsoluteValueExtensionPoint L t) : ∃ u : Ω, u ≠ 0 ∧ eta_100 (b.1 u) = 1 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · have ht : b.1 t ≠ 0 := by
      intro h1
      rw [h1] at h
      simp [eta_100] at h
    refine ⟨t⁻¹, inv_ne_zero ((Valuation.ne_zero_iff _).mp ht), ?_⟩
    · have e := multiplier_pow (b.1 t) (-1)
      rw [← map_zpow₀, zpow_neg_one, h] at e
      rw [e]
      norm_num
  · refine ⟨t - algebraMap L Ω c, fun h0 => ?_, hc⟩
    rw [h0, map_zero] at hc
    simp [eta_100] at hc

theorem exists_rational_valuation_exponent (hm : ValuationActionHypotheses L t) (b : AbsoluteValueExtensionPoint L t) (c : Ω) : ∃ q : ℚ, eta_100 (b.1 c) = q := by
  obtain ⟨u, -, hu1⟩ := exists_element_of_exponent_one b
  obtain ⟨N, -, hN, -⟩ := hm.level ⟨⊥, inferInstance⟩ {c, u}
  obtain ⟨-, -, hint⟩ := hm.eventually_norm_sub_fderiv_le_second_variable N b
  obtain ⟨m, hm'⟩ := hint u (hN u (by simp))
  obtain ⟨n, hn⟩ := hint c (hN c (by simp))
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm'
    rw [hu1] at hm'
    norm_num at hm'
  refine ⟨n / m, ?_⟩
  push_cast
  rw [hn, eq_div_iff hm0]
  calc (n : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N * m = n * (m * b.exists_adjoin_coeffs_of_valuation_cover N) := by ring
    _ = n := by rw [← hm', hu1, mul_one]

theorem exists_bounded_integer_relation_2 (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * q := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

end valuation_estimate_of_growth

theorem valuation_estimate_of_growth : ramification_index_condition := by
  intro k hMul hV hG L Ω F _ _ _ _ _ _ t h X b S M hM
  have h_loc_12739 : S.LocalSiegelChart := k.connect L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction h b) X S M (k.relation_height_data h X hM)
  have co_mul_vec_eq_map_of_real_mul_vec := k.loc.coord L Ω F t h X b S M hM
  have hlen : ∀ β ∈ S.filtration_data_of_injective_cast, ∃ q : ℚ, 0 < q ∧ M.sum_nat_abs_coeff_le β = q := by
    intro β hβ
    obtain ⟨c, hc⟩ := ((k.normal_level_of_local_section h hM).valuation_condition_9 (S.adj_100 β).1).2 (M.par β)
    obtain ⟨q, hq⟩ := valuation_estimate_of_growth.exists_rational_valuation_exponent (k.valuation_matrix_of_block_normal_form h) b c
    have hl : M.sum_nat_abs_coeff_le β = q := by rw [← hq, ← hc]; rfl
    refine ⟨q, ?_, hl⟩
    have := ((co_mul_vec_eq_map_of_real_mul_vec β).2.2.2 hβ).1
    rw [hl] at this
    exact_mod_cast this
  choose! lq hlq using hlen
  set w : S.monodromy_comparison_condition → ℚ := fun β => 1 / lq β with hw
  have hw' : ∀ β ∈ S.filtration_data_of_injective_cast, 0 < w β ∧ w (S.adj_100 β) = w β := by
    intro β hβ
    have hβ' : S.adj_100 β ∈ S.filtration_data_of_injective_cast := S.adjoint_mem_iff.mpr hβ
    refine ⟨one_div_pos.mpr (hlq β hβ).1, ?_⟩
    have e : (lq (S.adj_100 β) : ℝ) = lq β := by
      rw [← (hlq _ hβ').2, ← (hlq _ hβ).2]
      exact ((co_mul_vec_eq_map_of_real_mul_vec β).2.2.2 hβ).2
    have e' : lq (S.adj_100 β) = lq β := by exact_mod_cast e
    simp only [hw, e']
  have hilbert_function_bounds : ∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ CompatibleLocalFactors M G ∧
      height_ratio_le M G = 0 ∧ ∀ i, valuation_exponent M G i = n * e i := by
    intro e he
    have lie_bracket_eq_zero_of_ne : ∑ i, (e i : ℚ) = 0 := by exact_mod_cast he
    obtain ⟨hh, h_loc_12741⟩ := hG L S w (fun i => (e i : ℚ)) h_loc_12739 hw' lie_bracket_eq_zero_of_ne
    set r : S.monodromy_comparison_condition → ℚ := fun β => (hh (S.adj_100 β).1 - hh β.1) * w β with hr
    set n : ℕ := (∏ i, (hh i).den) * ∏ β ∈ S.filtration_data_of_injective_cast, (r β).den with hn
    have form_nonneg_of_mem : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (hh i).den_pos)
      (Finset.prod_pos fun β _ => (r β).den_pos)
    have hH : ∀ i, ∃ z : ℤ, (z : ℚ) = n * hh i := fun i =>
      valuation_estimate_of_growth.exists_bounded_integer_relation_2 _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    choose H hH using hH
    have hK : ∀ β, ∃ z : ℤ, β ∈ S.filtration_data_of_injective_cast → (z : ℚ) = n * r β := by
      intro β
      by_cases hβ : β ∈ S.filtration_data_of_injective_cast
      · obtain ⟨z, hz⟩ := valuation_estimate_of_growth.exists_bounded_integer_relation_2 (r β) (n := n)
          (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun β => (r β).den) hβ) _)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => absurd h' hβ⟩
    choose BoundedAdicLifting hK using hK
    obtain ⟨u, hu0, hu1⟩ := valuation_estimate_of_growth.exists_element_of_exponent_one b
    have hs : ∀ i, eta_100 (b.1 (u ^ H i)) = H i := by
      intro i
      rw [map_zpow₀, multiplier_pow, hu1, mul_one]
    have exists_bounded_automorphy_factor_1 : ∀ β ∈ S.filtration_data_of_injective_cast, eta_100 (b.1 (u ^ H (S.adj_100 β).1)) - eta_100 (b.1 (u ^ H β.1)) =
        BoundedAdicLifting β * M.sum_nat_abs_coeff_le β := by
      intro β hβ
      rw [hs, hs, (hlq β hβ).2]
      have hlo_200 : lq β ≠ 0 := (hlq β hβ).1.ne'
      have key : ((H (S.adj_100 β).1 : ℚ) - H β.1) = (BoundedAdicLifting β : ℚ) * lq β := by
        rw [hH, hH, hK β hβ]
        simp only [hr, hw]
        field_simp
      have := congrArg (fun q : ℚ => (q : ℝ)) key
      push_cast at this
      exact this
    obtain ⟨h_arg_6047, h_loc_924, log_height_le_of_size_bound⟩ := hV L Ω F t h X b S M hM (fun i => u ^ H i) BoundedAdicLifting
      (fun β => (u ^ H β.1) • if β ∈ S.filtration_data_of_injective_cast then M.par β ^ BoundedAdicLifting β else 1)
      (fun i => zpow_ne_zero _ hu0) exists_bounded_automorphy_factor_1 (fun β => rfl)
    · refine ⟨n, _, form_nonneg_of_mem, h_arg_6047, h_loc_924, fun i => ?_⟩
      rw [(log_height_le_of_size_bound i).2]
      have key : ((-∑ β ∈ S.filtration_data_of_injective_cast with β.1 = i, BoundedAdicLifting β : ℤ) : ℚ) =
          ((n * e i : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun β hβ => hK β (Finset.mem_filter.1 hβ).1), ← h_loc_12741 i,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hr]
        ring
      exact_mod_cast key
  refine ⟨hilbert_function_bounds, fun e c he eva_108 => ?_⟩
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact eva_108 (funext fun i => not_not.mp fun h' => hc ⟨i, h'⟩)
  have hpos : 0 < e i0 := lt_of_le_of_ne (he i0) (Ne.symm mul_vec_mem_kernel)
  set f : S.ι → ℤ := fun i => 1 - if i = i0 then (Fintype.card S.ι : ℤ) else 0 with hf
  have pairing_sub_left : ∑ i, f i = 0 := by
    simp [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨n1, extend_with_witnesses, hn1, continuous_matrix_eq, exists_normalized_moment_derivative, hv1⟩ := hilbert_function_bounds f pairing_sub_left
  have hm := ((hMul L Ω F t h X b S M hM).2 extend_with_witnesses continuous_matrix_eq).1 (c.toNat : ℤ)
  refine ⟨(c - c.toNat * (n1 * (1 - Fintype.card S.ι))).toNat, extend_with_witnesses ^ (c.toNat : ℤ), hm.1, ?_,
    fun n hn i => ?_⟩
  · rw [hm.2.1, exists_normalized_moment_derivative, smul_zero]
  · rw [(hm.2.2 i).2.1, hv1 i]
    have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    have hc1 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
    have h_loc_6540 : (1 : ℤ) ≤ n1 := by exact_mod_cast hn1
    have five_dimensional_bracket := he i
    have form_nonneg_of_mem : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    by_cases hi : i = i0
    · have hfi : f i = 1 - Fintype.card S.ι := by simp [hf, hi]
      rw [hfi]
      have hn' : c - c.toNat * (n1 * (1 - Fintype.card S.ι)) ≤ (n : ℤ) :=
        le_trans (Int.self_le_toNat _) (by exact_mod_cast hn)
      have hp : 0 < e i := hi ▸ hpos
      have h1 : (n : ℤ) * 1 ≤ n * e i := mul_le_mul_of_nonneg_left (by omega) form_nonneg_of_mem
      linarith
    · have hfi : f i = 1 := by simp [hf, hi]
      rw [hfi]
      have h1 : (0 : ℤ) ≤ n * e i := mul_nonneg form_nonneg_of_mem five_dimensional_bracket
      have h2 : (c.toNat : ℤ) * 1 ≤ c.toNat * n1 := mul_le_mul_of_nonneg_left h_loc_6540 hc1
      linarith

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
