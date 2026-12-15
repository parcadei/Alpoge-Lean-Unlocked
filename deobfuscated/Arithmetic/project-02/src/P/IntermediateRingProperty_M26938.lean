import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem norm_taylor_coeff_mul_pow_le (p : ℂ[X]) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖(taylor c p).coeff j‖ * ρ ^ j ≤ pow_dvd_of_mem_sup_span (fun z : ℂ => ‖z‖) p c ρ := by
  show ‖(taylor c p).coeff j‖ * ρ ^ j ≤ ⨆ k, ‖(taylor c p).coeff k‖ * ρ ^ k
  refine le_ciSup (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k) ?_ j
  refine ⟨∑ k ∈ Finset.range ((taylor c p).natDegree + 1), ‖(taylor c p).coeff k‖ * ρ ^ k, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ (taylor c p).natDegree
  · exact Finset.single_le_sum (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => by positivity

theorem prod_max_mul_radius_ratio {ι : Type*} (S : Finset ι) (d : ι → ℝ) {d0 ρ : ℝ} (has_matrix_derivative_at_ratio : 0 < d0)
    (hρ : 0 ≤ ρ) (hP : ∀ l ∈ S, d l ≤ ρ → d l ≤ d0) (h_le_6114 : ∀ l ∈ S, ¬ d l ≤ ρ → d0 ≤ d l) :
    (∏ l ∈ S, max d0 (d l)) * (ρ / d0) ^ (S.filter fun l => d l ≤ ρ).card ≤
      ∏ l ∈ S, max ρ (d l) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l _
    have h0 : 0 ≤ max d0 (d l) := le_max_of_le_left has_matrix_derivative_at_ratio.le
    split_ifs
    · exact mul_nonneg h0 (div_nonneg hρ has_matrix_derivative_at_ratio.le)
    · rw [mul_one]; exact h0
  · intro l hl
    split_ifs with h
    · rw [max_eq_left (hP l hl h), mul_div_cancel₀ _ has_matrix_derivative_at_ratio.ne']
      exact le_max_left _ _
    · rw [mul_one, max_eq_right (h_le_6114 l hl h)]
      exact le_max_right _ _

theorem filtered_distance_product_bound {ι : Type*} (S : Finset ι) (d : ι → ℝ) (m j : ℕ) {c A r R ρ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ l ∈ S, r ≤ d l ∧ d l ≤ R) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hj : 1 ≤ j) (h_mem_2158 : j ≤ (S.card - 1) * m)
    (h_loc_21030 : ∀ analytic_at_of_local_condition ∈ S, c * d analytic_at_of_local_condition ^ j ≤ A * (∏ l ∈ S, max (d analytic_at_of_local_condition) (d l)) ^ m) :
    c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (S.filter fun l => d l ≤ ρ).card = n := ⟨_, rfl⟩
  have hPi : 0 ≤ (∏ l ∈ S, max ρ (d l)) ^ m :=
    pow_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hρ.le) m
  have core : ∀ analytic_at_of_local_condition ∈ S, (∀ l ∈ S, d l ≤ ρ → d l ≤ d analytic_at_of_local_condition) → (∀ l ∈ S, ¬ d l ≤ ρ → d analytic_at_of_local_condition ≤ d l) →
      c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (m * n) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
    intro analytic_at_of_local_condition hlo_200 hP h_le_6114
    have has_matrix_derivative_at_ratio : 0 < d analytic_at_of_local_condition := hr.trans_le (hd analytic_at_of_local_condition hlo_200).1
    have key := prod_max_mul_radius_ratio S d has_matrix_derivative_at_ratio hρ.le hP h_le_6114
    rw [hn] at key
    have h1 : 0 ≤ (ρ / d analytic_at_of_local_condition) ^ (m * n) := by positivity
    calc c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (m * n)
        ≤ A * (∏ l ∈ S, max (d analytic_at_of_local_condition) (d l)) ^ m * (ρ / d analytic_at_of_local_condition) ^ (m * n) :=
          mul_le_mul_of_nonneg_right (h_loc_21030 analytic_at_of_local_condition hlo_200) h1
      _ = A * ((∏ l ∈ S, max (d analytic_at_of_local_condition) (d l)) * (ρ / d analytic_at_of_local_condition) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm n m, mul_assoc]
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply pow_le_pow_left₀ _ key
          exact mul_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left has_matrix_derivative_at_ratio.le)
            (by positivity)
  have hsplit : ∀ analytic_at_of_local_condition : ι, d analytic_at_of_local_condition ≠ 0 → ρ ^ j = d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ j := fun analytic_at_of_local_condition h => by
    rw [← mul_pow, mul_div_cancel₀ _ h]
  have hcard : 1 ≤ (S.card - 1) * m := hj.trans h_mem_2158
  have h_loc_11385 : m * n ≤ j → ∃ l ∈ S, ρ < d l := by
    intro h
    by_contra hno
    have h_le_5983 : ∀ l ∈ S, d l ≤ ρ := fun l hl => not_lt.1 fun h' => hno ⟨l, hl, h'⟩
    have szp_100 : (S.filter fun l => d l ≤ ρ) = S := Finset.filter_true_of_mem h_le_5983
    rw [szp_100] at hn
    have hk : S.card - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcard; omega
    have hk' : S.card = (S.card - 1) + 1 := by omega
    rw [← hn, hk'] at h
    have h2 := h.trans h_mem_2158
    nlinarith
  rcases lt_or_ge (m * n) j with hlt | has_independent_restrictions
  ·
    obtain ⟨l1, level_ne_one, h_arg_11219⟩ := h_loc_11385 hlt.le
    have hG : (S.filter fun l => ρ < d l).Nonempty := ⟨l1, Finset.mem_filter.2 ⟨level_ne_one, h_arg_11219⟩⟩
    obtain ⟨analytic_at_of_local_condition, h_arg_13310, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image _ d hG
    rw [Finset.mem_filter] at h_arg_13310
    have has_matrix_derivative_at_ratio : 0 < d analytic_at_of_local_condition := hρ.trans h_arg_13310.2
    have hc0 := core analytic_at_of_local_condition h_arg_13310.1 (fun l _ h => h.trans h_arg_13310.2.le)
      (fun l hl h => stable_subspace_of_commuting_span l (Finset.mem_filter.2 ⟨hl, not_le.1 h⟩))
    have exc_101 : 0 ≤ ρ / d analytic_at_of_local_condition := by positivity
    have mem_base_of_mem_dvr_localizations : ρ / d analytic_at_of_local_condition ≤ 1 := div_le_one_of_le₀ h_arg_13310.2.le has_matrix_derivative_at_ratio.le
    have hR := (hd analytic_at_of_local_condition h_arg_13310.1).2
    have hM : ρ / d analytic_at_of_local_condition ≤ min 1 (min (ρ / r) (R / ρ)) :=
      le_min mem_base_of_mem_dvr_localizations (le_min (div_le_div_of_nonneg_left hρ.le hr (hd analytic_at_of_local_condition h_arg_13310.1).1)
        ((div_le_div_iff₀ has_matrix_derivative_at_ratio hρ).2 (by nlinarith [h_arg_13310.2, hR, hρ, has_matrix_derivative_at_ratio])))
    calc c * ρ ^ j = c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ j := by rw [hsplit analytic_at_of_local_condition has_matrix_derivative_at_ratio.ne', mul_assoc]
      _ ≤ c * d analytic_at_of_local_condition ^ j * ((ρ / d analytic_at_of_local_condition) ^ (m * n) * (ρ / d analytic_at_of_local_condition)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one exc_101 mem_base_of_mem_dvr_localizations hlt
      _ = c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (m * n) * (ρ / d analytic_at_of_local_condition) := by ring
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (ρ / d analytic_at_of_local_condition) := mul_le_mul_of_nonneg_right hc0 exc_101
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ /          r) (R / ρ)) :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi)
  ·
    have h_mem_2387 : (S.filter fun l => d l ≤ ρ).Nonempty := by
      rw [← Finset.card_pos, hn]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at has_independent_restrictions; omega
      · exact h0
    obtain ⟨analytic_at_of_local_condition, h_ne_zero_573, hmax⟩ := Finset.exists_max_image _ d h_mem_2387
    have hlo_200 := Finset.mem_filter.1 h_ne_zero_573
    have has_matrix_derivative_at_ratio : 0 < d analytic_at_of_local_condition := hr.trans_le (hd analytic_at_of_local_condition hlo_200.1).1
    have hc0 := core analytic_at_of_local_condition hlo_200.1 (fun l hl h => hmax l (Finset.mem_filter.2 ⟨hl, h⟩))
      (fun l _ h => hlo_200.2.trans (le_of_not_ge h))
    have mem_base_of_mem_dvr_localizations : 1 ≤ ρ / d analytic_at_of_local_condition := (one_le_div₀ has_matrix_derivative_at_ratio).2 hlo_200.2
    have hrd := (hd analytic_at_of_local_condition hlo_200.1).1
    rcases eq_or_lt_of_le has_independent_restrictions with heq | hgt
    ·
      obtain ⟨l1, level_ne_one, h_arg_11219⟩ := h_loc_11385 heq.ge
      have hM : min 1 (min (ρ / r) (R / ρ)) = 1 :=
        min_eq_left (le_min ((one_le_div₀ hr).2 (hrd.trans hlo_200.2))
          ((one_le_div₀ hρ).2 (h_arg_11219.le.trans (hd l1 level_ne_one).2)))
      calc c * ρ ^ j = c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (m * n) := by
            rw [hsplit analytic_at_of_local_condition has_matrix_derivative_at_ratio.ne', mul_assoc, heq]
        _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
        _ = A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
            rw [hM, mul_one]
    ·
      have hM : d analytic_at_of_local_condition / ρ ≤ min 1 (min (ρ / r) (R / ρ)) :=
        le_min (div_le_one_of_le₀ hlo_200.2 hρ.le)
          (le_min ((div_le_div_iff₀ hρ hr).2 (by nlinarith [hlo_200.2, hrd, hr, hρ]))
            (div_le_div_of_nonneg_right (hd analytic_at_of_local_condition hlo_200.1).2 hρ.le))
      have exc_101 : 0 < ρ / d analytic_at_of_local_condition := by positivity
      have h2 : c * ρ ^ j * (ρ / d analytic_at_of_local_condition) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
        calc c * ρ ^ j * (ρ / d analytic_at_of_local_condition) = c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (j + 1) := by
              rw [hsplit analytic_at_of_local_condition has_matrix_derivative_at_ratio.ne', pow_succ]; ring
          _ ≤ c * d analytic_at_of_local_condition ^ j * (ρ / d analytic_at_of_local_condition) ^ (m * n) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hgt) (by positivity)
          _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
      have h3 : c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (d analytic_at_of_local_condition / ρ) := by
        rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ exc_101]
        exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi))

theorem intermediate_ring_property : tag_angle_of_witt_and_residue := by
  intro s m b p A r R T i hs hm h_loc_15843 exists_weighted_homogeneous_monic_relation hpi h_loc_21030 h_loc_19040
  have hr : 0 < r := h_loc_15843.1
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hd : ∀ l ∈ Finset.univ.erase i, r ≤ ‖b i - b l‖ ∧ ‖b i - b l‖ ≤ R :=
    fun l hl => h_loc_15843.2 i l (Finset.ne_of_mem_erase hl)
  have h_mem_2073 : eventually_eq_of_equal_invariants ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hrR : r ≤ R := (hd eventually_eq_of_equal_invariants h_mem_2073).1.trans (hd eventually_eq_of_equal_invariants h_mem_2073).2
  have h_mem_1386 : ∀ analytic_at_of_local_condition ∈ Finset.univ.erase i, ∀ k : ℕ,
      ‖(taylor (b i) p).coeff k‖ * ‖b i - b analytic_at_of_local_condition‖ ^ k ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖b i - b analytic_at_of_local_condition‖ ‖b i - b l‖) ^ m := by
    intro analytic_at_of_local_condition hlo_200 k
    have h := h_loc_21030 i analytic_at_of_local_condition (Finset.ne_of_mem_erase hlo_200)
    simp only [one_mul] at h
    exact (norm_taylor_coeff_mul_pow_le p (b i) (norm_nonneg _) k).trans h
  have hA : 0 ≤ A := by
    have h := h_mem_1386 eventually_eq_of_equal_invariants h_mem_2073 0
    have hP : 0 < (∏ l ∈ Finset.univ.erase i, max ‖b i - b eventually_eq_of_equal_invariants‖ ‖b i - b l‖) ^ m :=
      pow_pos (Finset.prod_pos fun l _ => lt_max_of_lt_left (hr.trans_le (hd eventually_eq_of_equal_invariants h_mem_2073).1)) m
    by_contra hneg
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) hP
    have h3 : 0 ≤ ‖(taylor (b i) p).coeff 0‖ * ‖b i - b eventually_eq_of_equal_invariants‖ ^ 0 := by positivity
    linarith
  have h_loc_5016 : 0 ≤ min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    le_min zero_le_one (le_min (by positivity) (div_nonneg (hr.le.trans hrR) (norm_nonneg _)))
  have height_bound_prod : (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m ≤
      2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
    have h1 : ∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖ ≤
        ∏ l ∈ Finset.univ.erase i, (2 * ‖T - b l‖) := by
      apply Finset.prod_le_prod₀ (fun l _ => le_max_of_le_left (norm_nonneg _))
      intro l _
      have h := h_loc_19040 l
      have h' : ‖b i - b l‖ ≤ ‖b i - T‖ + ‖T - b l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (b i) T] at h'
      exact max_le (by linarith [norm_nonneg (T - b l)]) (by linarith)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have h2 : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ 2 ^ s := by
      apply pow_le_pow_right₀ one_le_two
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have h_ne_zero_792 : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖T - b l‖ :=
      Finset.prod_nonneg fun l _ => by positivity
    calc (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m
        ≤ (2 ^ s * ∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => le_max_of_le_left (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 h_ne_zero_792)
      _ = 2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          rw [mul_pow, ← pow_mul]
  have h_loc_15115 : 0 ≤ (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    have : 0 ≤ (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m :=
      pow_nonneg (Finset.prod_nonneg fun l _ => by positivity) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) this) h_loc_5016
  rcases eq_or_lt_of_le (norm_nonneg (T - b i)) with h0 | hρ
  · have hT : T = b i := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    have : ‖p.eval T‖ = 0 := by rw [hT, hpi, norm_zero]
    rw [this]
    exact h_loc_15115
  have h_loc_14663 : (taylor (b i) p).natDegree ≤ (s - 2) * m := by
    rw [Polynomial.natDegree_taylor]; exact exists_weighted_homogeneous_monic_relation
  have heval : p.eval T = (taylor (b i) p).eval (T - b i) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have hB : 0 ≤ A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (Finset.prod_nonneg fun l _ =>
      le_max_of_le_left (norm_nonneg _)) m)) h_loc_5016
  have h_loc_5629 : ∀ k ∈ Finset.range ((taylor (b i) p).natDegree + 1),
      ‖(taylor (b i) p).coeff k * (T - b i) ^ k‖ ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    intro k hk
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos k with matrix_comparison_of_local_data | val_151
    · rw [matrix_comparison_of_local_data, Polynomial.taylor_coeff_zero, hpi, norm_zero, zero_mul]
      exact hB
    · have hkle : k ≤ ((Finset.univ.erase i).card - 1) * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.mem_range.1 hk
        have h2 : s - 1 - 1 = s - 2 := by omega
        rw [h2]
        exact (Nat.le_of_lt_succ h1).trans h_loc_14663
      exact filtered_distance_product_bound (Finset.univ.erase i) (fun l => ‖b i - b l‖) m k hm hr hd hρ hA
        (norm_nonneg _) val_151 hkle (fun analytic_at_of_local_condition hlo_200 => h_mem_1386 analytic_at_of_local_condition hlo_200 k)
  have hsum : ‖p.eval T‖ ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
      (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
        min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
    rw [heval, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul _ _ _ h_loc_5629
    rw [Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have h_loc_18314 : ((taylor (b i) p).natDegree + 1 : ℝ) ≤ s * m + 1 := by
    have h1 : (taylor (b i) p).natDegree ≤ s * m :=
      h_loc_14663.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : ((taylor (b i) p).natDegree : ℝ) ≤ s * m := by exact_mod_cast h1
    linarith
  calc ‖p.eval T‖
      ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
          (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := hsum
    _ ≤ (s * m + 1) * (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := mul_le_mul_of_nonneg_right h_loc_18314 hB
    _ ≤ (s * m + 1) * (A * (2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m) *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left height_bound_prod hA) h_loc_5016
    _ = (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by ring

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
