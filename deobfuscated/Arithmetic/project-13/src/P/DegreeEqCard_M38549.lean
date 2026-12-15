import P.ExistsGluedResidueData_M97681
import P.PolynomialBoundNonneg_M41267

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial NumberFieldForms_1

theorem polynomial_height_bound_of_uniformity_1 : polynomial_height_bound_of_uniformity := by
  intro h_loc_11649 F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := h_loc_11649 F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h_lt_325 : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [h_lt_325], by simp [h_lt_325], fun i _ => by simp [h_lt_325]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, weighted_height_zero] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.exists_glued_residue_data '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have h_loc_14253 : ∀ i, N.exists_glued_residue_data i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [residue_coordinate_eq N i, hH i]; simp only [hai]
  have h_mem_921 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have valuation_condition_of_analytic_hypotheses : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have h_le_3772 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have hle_101 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have h_loc_5913 : ∀ i, i ≠ i₁ → N.exists_glued_residue_data i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact eval_vanishing_transfer (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr h_mem_921)) 2).trans
        (sup_sq_le_sq_sup I L)
    have h4 : N.exists_glued_residue_data i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [h_loc_14253 i, exists_ad_nilpotent_eigenvector_of_row_pairings, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have h_loc_23044 : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => mem_span_vars_of_constant_zero _ (hx j).2.1
  have hle_122 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.polynomial_degree_condition_85 i).1 μ hμ]; simp
  have h_loc_10250 : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra eva_108
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => eva_108 (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have abv_100 := (N.polynomial_degree_condition_85 i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have h_loc_1738 : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact mem_variable_span_power x h_loc_23044 _ (pderiv_mem_variable_span _ (hle_122 i) j)
  have h_le_4560 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have h_lt_598 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem h_le_4560) m
  have polynomial_differentiation : a i₂ ≠ 0 := by
    rw [hai]; exact ne_zero_of_place_lower_bound _ (Real.exp A) (Real.exp_pos A) fun w => (N.infinite_place_bounds w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ polynomial_differentiation, mul_one]
  have h_ne_zero_275 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ polynomial_differentiation, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have h_mem_1604 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h_le_3772 j]; ring
    rw [hT i, hsum, hS i, h_le_3772 i]; ring
  have h_loc_4651 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, h_le_296, h_le_5140, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have blo_104 : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.exists_glued_residue_data i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨mem_base_of_mem_dvr_localizations, h_mem_58, h_loc_847, h_lt_894, h_le_3501, matrix_differential_eq, h_arg_3464⟩ := exp_difference_bounds m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at mem_base_of_mem_dvr_localizations h_mem_58 h_loc_847 h_lt_894
  rw [← hρ] at h_lt_894
  have exc_101 : 0 ≤ t := by rw [ht]; positivity
  have h_lt_505 : 0 ≤ ρ := by rw [hρ]; positivity
  have h_loc_1940 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_loc_18478 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_loc_14065 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, weighted_polynomial_height ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have h_loc_20700 : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact house_le_of_forall_le _ _ fun w => (N.infinite_place_bounds w).2
    · rw [hai]; exact (N.truncated_coefficient_le j hj).trans (by linarith [Real.exp_pos A])
  have h_le_4616 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.truncated_coefficient_le j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact house_inv_le_inv _ _ (Real.exp_pos A) fun w => (N.infinite_place_bounds w).1
  have smo_100 : ∀ i j, weighted_polynomial_height ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact height_aeval_le_quadratic ℓ β t m x (H i) j exc_101 mem_base_of_mem_dvr_localizations hxn (hle_122 i) (h_loc_10250 i) (h_loc_1738 i)
  have h_le_1979 : ∀ j, weighted_polynomial_height ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := weighted_height_sub_le ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := weighted_height_sub_le ℓ (X j) (C (a j) * X i₁)
    have h3 := weighted_norm_mul_le_1 ℓ (C (a j)) (X i₁)
    rw [weighted_height_var] at h2; rw [polynomial_house_const, weighted_height_var] at h3
    have h4 := mul_le_mul_of_nonneg_right (h_loc_20700 j) h_loc_1940
    linarith [hxn j]
  have analytic_bound_of_normalizer_reduction : ∀ j, weighted_polynomial_height ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := weighted_height_sub_le ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := weighted_height_sub_le ℓ (X j) (x j)
    have h3 := weighted_norm_mul_le_1 ℓ (C (a j)) (x i₁)
    rw [weighted_height_var] at h2; rw [polynomial_house_const] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have h_loc_15947 : ∀ j, weighted_polynomial_height ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (h_loc_20700 j) exc_101
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, h_loc_14065]; ring
    linarith [analytic_bound_of_normalizer_reduction j]
  have h_loc_7038 : weighted_polynomial_height ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, weighted_polynomial_height ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (weighted_norm_mul_le_1 ℓ _ _).trans ?_
      rw [polynomial_house_const]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (h_loc_20700 j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, h_loc_18478, mul_one]
      exact mul_le_mul (smo_100 i₂ j) h1 (house_nonneg _) h_lt_505
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (weighted_norm_sum_le_sum ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_loc_23147 : weighted_polynomial_height ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have h_loc_8439 : 0 ≤ weighted_polynomial_height ℓ ε := polynomial_bound_nonneg_1 ℓ ε
    have coordinate_height_bound_one : weighted_polynomial_height ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, weighted_polynomial_height ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (weighted_polynomial_height ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, weighted_polynomial_height ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg h_loc_8439 n
      have hp : 0 ≤ weighted_polynomial_height ℓ ε ^ m := pow_nonneg h_loc_8439 m
      nlinarith
    calc weighted_polynomial_height ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ weighted_polynomial_height ℓ (C (a i₂)⁻¹) * weighted_polynomial_height ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          weighted_norm_mul_le_1 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [polynomial_house_const]
          refine mul_le_mul hinv ?_ (polynomial_bound_nonneg_1 ℓ _) (by positivity)
          refine (weighted_norm_sum_le_sum ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← weighted_height_neg ℓ ε]
          exact polynomial_norm_pow_le_1 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → weighted_polynomial_height ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := weighted_height_add_le ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [polynomial_house_const] at h1
    have h2 : weighted_polynomial_height ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (weighted_norm_sum_le_sum ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_norm_mul_le_1 ℓ _ _).trans
        (by rw [polynomial_house_const]; exact mul_le_mul (smo_100 i j) (h_loc_20700 j) (house_nonneg _) h_lt_505))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := h_le_4616 i hi
    linarith
  have module_condition_of_extension : ∀ i, i ≠ i₂ → weighted_polynomial_height ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := weighted_norm_mul_le_1 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) h_loc_23147 (polynomial_bound_nonneg_1 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, h_loc_18478] at h2
    linarith
  have h_loc_13634 : weighted_polynomial_height ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := weighted_height_add_le ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : weighted_polynomial_height ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (weighted_norm_sum_le_sum ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_norm_mul_le_1 ℓ _ _).trans
        (mul_le_mul (smo_100 i₂ j) (h_le_1979 j) (polynomial_bound_nonneg_1 ℓ _) h_lt_505))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right matrix_differential_eq h_loc_1940]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right h_lt_894 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [h_le_1979 i₂]
  have h_le_2719 : ∀ i, i ≠ i₁ → i ≠ i₂ → weighted_polynomial_height ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 norm_inv_two_mul_i_le_one
    rw [hΓ i hi1 norm_inv_two_mul_i_le_one]
    have h1 := weighted_height_add_le ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, weighted_polynomial_height ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := weighted_height_sub_le ℓ (e i j) (q i * e i₂ j)
      have h5 := weighted_norm_mul_le_1 ℓ (q i) (e i₂ j)
      have abv_100 := mul_le_mul (module_condition_of_extension i norm_inv_two_mul_i_le_one) (smo_100 i₂ j) (polynomial_bound_nonneg_1 ℓ _) zero_le_one
      linarith [smo_100 i j]
    have h2 : weighted_polynomial_height ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (weighted_norm_sum_le_sum ℓ _ _).trans (Finset.sum_le_sum fun j _ => (weighted_norm_mul_le_1 ℓ _ _).trans
        (mul_le_mul (hc j) (h_loc_15947 j) (polynomial_bound_nonneg_1 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := analytic_bound_of_normalizer_reduction i
    have h4 := mul_le_mul_of_nonneg_right (h_le_4616 i norm_inv_two_mul_i_le_one) exc_101
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right h_lt_894 h_loc_1940
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.exists_glued_residue_data i₁ = -δ i₁ := by
        rw [h_le_296, h_loc_14253 i₁, hle_101, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (h_mem_921 i₁)
    · rw [h_le_5140, ← neg_sub]; exact neg_mem (h_loc_5913 i₂ h12.symm)
    · by_cases norm_inv_two_mul_i_le_one : i = i₂
      · rw [norm_inv_two_mul_i_le_one, h_le_5140, ← neg_sub]; exact blo_104 (neg_mem (h_loc_5913 i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, h_ne_zero_275]; ring
        have local_valuation_transfer_of_variable_family : Γ i - N.exists_glued_residue_data i = -(N.exists_glued_residue_data i - T i) + q i * (N.exists_glued_residue_data i₂ - T i₂) - q i * N.exists_glued_residue_data i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi norm_inv_two_mul_i_le_one, h_loc_4651 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * h_mem_1604 i + q i * h_mem_1604 i₂ + q i * valuation_condition_of_analytic_hypotheses +
            w * hq'
        rw [local_valuation_transfer_of_variable_family]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (blo_104 (neg_mem (h_loc_5913 i hi)))
          (blo_104 (Ideal.mul_mem_left _ _ (h_loc_5913 i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_lt_598)))
  · rw [h_le_296]; linarith [hxn i₁]
  · rw [h_le_5140]; exact h_loc_13634
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, h_le_296]; linarith [hxn i₁]
    · exact h_le_2719 i hi1 hi

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ArithmeticPolynomialMaps
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev section_field_1 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def label_count (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (section_field_1 j) 1

def expanded_multiindex_support (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem label_count_eq_card (J : Finset (Fin (r * k))) (i : Fin r) :
    label_count J i = (J.filter fun j => section_field_1 j = i).card := by
  simp [label_count, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degree_eq_card (J : Finset (Fin (r * k))) : (label_count J).degree = J.card := by
  simp [label_count, map_sum]

theorem prod_label_count {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (label_count J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (section_field_1 j) := by
  rw [label_count, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem expanded_label_count {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    label_count (expanded_multiindex_support (k := k) μ) = μ := by
  ext i
  rw [label_count_eq_card]
  have : ((expanded_multiindex_support (k := k) μ).filter fun j => section_field_1 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [expanded_multiindex_support, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem mem_degree_window_iff {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ witt_root_ceiling_bounds r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [witt_root_ceiling_bounds, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem label_count_mem_degree_window {m : ℕ} (I : linear_independence_data m (r * k)) : label_count I.1 ∈ witt_root_ceiling_bounds r m := by
  rw [mem_degree_window_iff, degree_eq_card]
  exact I.2

def vanishes_to_order {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem vanishes_to_order.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : vanishes_to_order a p) (hq : vanishes_to_order b q) : vanishes_to_order (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem vanishes_to_order_zero {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : vanishes_to_order 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishes_of_constant_coeff_zero {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : vanishes_to_order 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem vanishes_to_order_pow {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : vanishes_to_order 1 p) (n : ℕ) : vanishes_to_order n (p ^ n) := by
  induction n with
  | zero => exact vanishes_to_order_zero _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def substitution_coefficient {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem vanishes_to_order_aeval_monomial {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    vanishes_to_order ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact vanishes_to_order_zero _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (vanishes_to_order_pow (vanishes_of_constant_coeff_zero (hΦ i)) _).mul ih

theorem substitution_coeff_zero_of_degree_lt {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    substitution_coefficient Φ μ ν = 0 :=
  vanishes_to_order_aeval_monomial hΦ ν μ h

theorem monomial_eq_const_mul_monomial {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_monomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * substitution_coefficient Φ μ ν := by
  rw [monomial_eq_const_mul_monomial, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, substitution_coefficient]

theorem low_degree_coeff_aeval {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ witt_root_ceiling_bounds r m, T.coeff ν * substitution_coefficient Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [mem_degree_window_iff, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [substitution_coeff_zero_of_degree_lt hΦ (by omega), mul_zero]

section NormalizedMomentBounds
variable {F : Type} [Field F]

def subset_coefficient_value (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def weighted_polynomial_endomorphism (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (label_count J) (c J)

theorem translate_monomial_powerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    taylor_hom_subst s (monomial (label_count J) a) =
      ∑ I ∈ J.powerset, monomial (label_count I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (section_field_1 j)) := by
  rw [taylor_hom_subst, aeval_monomial, prod_label_count]
  have log_height_add_le_of_finrank_le : ∀ j : Fin (r * k),
      (C (s (section_field_1 j)) + X (section_field_1 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (section_field_1 j) + C (s (section_field_1 j)) := fun _ => add_comm _ _
  simp only [log_height_add_le_of_finrank_le]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (section_field_1 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (label_count I) 1 := by
    rw [label_count, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem weighted_endomorphism_expansion (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    taylor_hom_subst s (weighted_polynomial_endomorphism c) = ∑ I, monomial (label_count I) (subset_coefficient_value s c I) := by
  have h1 : taylor_hom_subst s (weighted_polynomial_endomorphism c) = ∑ J, taylor_hom_subst s (monomial (label_count J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [translate_monomial_powerset, subset_coefficient_value, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have ten_101 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [ten_101, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phased_period_coordinate
  split_ifs
  · rfl
  · simp

theorem subset_sum_eq_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (weighted_polynomial_endomorphism c) := by
  rw [value_1, weighted_polynomial_endomorphism, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_label_count, phased_period_coordinate, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_of_repeated_value_zero {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (taylor_hom_subst s (weighted_polynomial_endomorphism c))).coeff μ =
      ∑ I : linear_independence_data m (r * k), substitution_coefficient Φ μ (label_count I.1) * subset_coefficient_value s c I.1 := by
  rw [weighted_endomorphism_expansion, map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial, mul_comm (subset_coefficient_value s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : subset_coefficient_value s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [substitution_coeff_zero_of_degree_lt hΦ (by rw [degree_eq_card]; omega), zero_mul]

end NormalizedMomentBounds

end w_arith.AllDegreesForm_1.ArithmeticPolynomialMaps

end
