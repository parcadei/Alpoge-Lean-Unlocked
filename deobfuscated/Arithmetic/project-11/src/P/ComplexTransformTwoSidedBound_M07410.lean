import P.NumberFieldPolynomialProperty_M65210

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData

variable [Pol_100]


private theorem hundred_mul_cube_le_size (k : ℕ) : 100 * k ^ 3 ≤ Pol_100.sz k :=
    by have := Pol_100.exi_138 k; omega

private theorem complex_transform_two_sided_bound (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < ArithmeticGrowth.polynomial_weight_1 k s j ∧ 0 ≤ ArithmeticGrowth.polynomial_weight_1 k s (j - 1) ∧ ArithmeticGrowth.polynomial_weight_1 k s (j
        - 1) ≤ ArithmeticGrowth.polynomial_weight_1 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ ArithmeticGrowth.real_place_factor_1 k s ∧ ArithmeticGrowth.real_place_factor_1 k s ≤ ArithmeticGrowth.polynomial_weight_1 k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * ArithmeticGrowth.poly_growth_constant k) := by
    unfold ArithmeticGrowth.poly_growth_constant; apply one_div_pos.mpr; nlinarith
  have hr : ArithmeticGrowth.degree_constant_3 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold ArithmeticGrowth.degree_constant_3; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : ArithmeticGrowth.polynomial_weight_1 k s j = 1 / (4 * ArithmeticGrowth.poly_growth_constant k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold ArithmeticGrowth.polynomial_weight_1; rw [if_neg (by omega), hr]
  have hc1 : ArithmeticGrowth.polynomial_weight_1 k s 1 = 1 / (4 * ArithmeticGrowth.poly_growth_constant k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold ArithmeticGrowth.polynomial_weight_1; rw [if_neg (by omega), hr]
  have hcpos : 0 < ArithmeticGrowth.polynomial_weight_1 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h_lt_357 : 0 < ArithmeticGrowth.polynomial_weight_1 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have h_le_3601 : 0 ≤ ArithmeticGrowth.polynomial_weight_1 k s (j - 1) ∧ ArithmeticGrowth.polynomial_weight_1 k s (j - 1) ≤
      ArithmeticGrowth.polynomial_weight_1 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : ArithmeticGrowth.polynomial_weight_1 k s (j - 1) = 1 / (4 * ArithmeticGrowth.poly_growth_constant k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold ArithmeticGrowth.polynomial_weight_1; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : ArithmeticGrowth.polynomial_weight_1 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold ArithmeticGrowth.polynomial_weight_1; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h_loc_3150 : ArithmeticGrowth.real_place_factor_1 k s = ArithmeticGrowth.polynomial_weight_1 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold ArithmeticGrowth.real_place_factor_1; rw [← hr]; ring
  have h_le_7076 : ArithmeticGrowth.polynomial_weight_1 k s 1 ≤ ArithmeticGrowth.polynomial_weight_1 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, h_le_3601.1, h_le_3601.2, ?_, ?_⟩
  · rw [h_loc_3150]; exact div_nonneg (mul_nonneg h_lt_357.le hr0.le) (by norm_num)
  · rw [h_loc_3150]
    have := mul_le_mul_of_nonneg_right h_le_7076 hr0.le
    linarith

private theorem polynomial_parameter_estimate_1 (K R w c e c1 exists_rational_intertwiner_of_weight_vanishing mu ga coordinate_mem_of_residue_derivation S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (h_le_4032 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h_loc_17464 : 0 ≤ exists_rational_intertwiner_of_weight_vanishing) (h_loc_3150 : exists_rational_intertwiner_of_weight_vanishing ≤ w / 20) (h_loc_24055 : mu ≤ (1 + 2 * K) * exists_rational_intertwiner_of_weight_vanishing) (h_ne_zero_927 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h_loc_21574 : coordinate_mem_of_residue_derivation ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * exists_rational_intertwiner_of_weight_vanishing) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * exists_rational_intertwiner_of_weight_vanishing ≤ S) :
    c * coordinate_mem_of_residue_derivation + mu + exists_rational_intertwiner_of_weight_vanishing + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h_loc_1336 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hlo_118 : 0 < R := by linarith
  have height_cons_one_le_sum : 0 ≤ 1 / R := one_div_nonneg.mpr hlo_118.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR height_cons_one_le_sum
    have h_loc_16840 : R * (1 / R) = 1 := mul_one_div_cancel hlo_118.ne'
    linarith
  have h_le_7426 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have h_le_1501 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have constraint_indicator_product := mul_le_mul_of_nonneg_left hF h_le_7426
  have joint_observable_filtration := mul_le_mul_of_nonneg_left hF h_le_1501
  have decode_assignment : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have scaled_corrections_mem_valuation_subring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right h_le_4032 hu1
  have BinaryPolynomial_1 : exists_rational_intertwiner_of_weight_vanishing * (1 / K) ≤ exists_rational_intertwiner_of_weight_vanishing := mul_le_of_le_one_right h_loc_17464 hu1
  have finite_place_chordal_distance_properties : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg h_le_4032 (mul_nonneg (by positivity) height_cons_one_le_sum)
  have height_condition_finitely_generated_subfield : 0 ≤ exists_rational_intertwiner_of_weight_vanishing * (K ^ 2 * (1 / R)) := mul_nonneg h_loc_17464 (mul_nonneg (by positivity) height_cons_one_le_sum)
  have exists_embedding_of_dvd_discr : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h_ne_zero_927 hw
  have is_admissible_complex_tuple : exists_rational_intertwiner_of_weight_vanishing * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h_loc_3150 hga h_ne_zero_927 (by linarith)
  have log_discr_le_finrank_sq_mul_sum_log_primes : K * exists_rational_intertwiner_of_weight_vanishing ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h_loc_3150 hK0.le
  have num_106 : exists_rational_intertwiner_of_weight_vanishing ≤ K * exists_rational_intertwiner_of_weight_vanishing := le_mul_of_one_le_left h_loc_17464 hK
  have FieldPolynomialRelations : 12 * K ^ 4 * w * coordinate_mem_of_residue_derivation ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h_loc_21574 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have FreeGradedGenerators : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right FreeGradedGenerators hw
  have lie_word_functional_list : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans FreeGradedGenerators) hw
  have analytic_index_list_1 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h_loc_1336
  linarith

private theorem finite_degree_sum_bound {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have h_loc_5629 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hne_106 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hne_106
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have h_loc_1 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => h_loc_5629 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem weighted_degree_sum_bound {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hlo_118 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have h_loc_5254 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hlo_118.le)
  have h_le_1245 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have h_loc_5629 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact h_loc_5254
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum h_loc_5629
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h_loc_5254)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard h_loc_5254
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have combine_arithmetic_bounds : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hei_109 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left combine_arithmetic_bounds ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h_le_1245 (by linarith)
  linarith

theorem finite_family_estimate_2 : polynomial_bound_statement := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ matrix_condition_of_ring_condition hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h_loc_1336 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (Pol_100.sz k : ℝ) := by exact_mod_cast hundred_mul_cube_le_size k
  have hlo_118 : (0 : ℝ) < Pol_100.sz k := by linarith
  have h_mem_219 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : ArithmeticGrowth.degree_constant_3 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ ArithmeticGrowth.degree_constant_3 k := by rw [heC]; positivity
  have h_le_1539 : ArithmeticGrowth.degree_constant_3 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h_le_7055 : ArithmeticGrowth.degree_constant_3 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h_le_1539
  have h_le_4733 : 0 ≤ ArithmeticGrowth.degree_constant_3 k / k := div_nonneg he0 hK0.le
  have h_lt_1332 : ∀ j, j < s → ∑ f, (g j f : ℝ) * matrix_condition_of_ring_condition j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * matrix_condition_of_ring_condition j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right h_mem_219 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have h_le_1296 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h_lt_1332 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have even_theta_relations_of_arithmetic_data : ∀ l, ⌈(τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ)⌉₊ < Pol_100.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) hlo_118.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (Pol_100.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hlo_118.le
    have h3 : (⌈(τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ)⌉₊ : ℝ) < Pol_100.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ)⌉₊ ≤ k * k * Pol_100.sz
      k := by
    intro i
    have h_loc_4694 := h_le_1296 i i.isLt
    have h_ne_zero_669 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ) := mul_nonneg
        (by linarith) hlo_118.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (Pol_100.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlo_118.le
    have h4 : (Pol_100.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (Pol_100.sz k : ℝ) := le_mul_of_one_le_left hlo_118.le hK2
    have h3 : (⌈(γ i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * Pol_100.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ)⌉₊, even_theta_relations_of_arithmetic_data l⟩,
      fun i => ⟨⌈(γ i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (Pol_100.sz k : ℝ) ≤ matrix_condition_of_ring_condition i f)), ?_, ?_, ?_⟩

  · unfold indexed_polynomial_growth
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) hlo_118.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + ArithmeticGrowth.degree_constant_3 k / k) * (Pol_100.sz k : ℝ))
      have h3 : (τ l + ArithmeticGrowth.degree_constant_3 k / k + 3 / (Pol_100.sz k : ℝ)) * (Pol_100.sz k : ℝ) = (τ l +
          ArithmeticGrowth.degree_constant_3 k / k) *
          (Pol_100.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hlo_118.ne']
      unfold coordinate_norm
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hlo_118]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hlo_118, h3]
        apply max_le <;> linarith
    · intro i
      unfold indexed_coordinate_weight
      dsimp only
      rw [le_div_iff₀ hlo_118]
      exact Nat.le_ceil _
  · unfold indexed_direction_condition
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold ArithmeticGrowth.weighted_degree_scale ArithmeticGrowth.polynomial_family_evaluation_bound_1 ArithmeticGrowth.polynomial_growth_factor indexed_coordinate_weight
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ne_zero_1184, h_le_322, h_ne_zero_1249, h_loc_11197⟩ := complex_transform_two_sided_bound k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ ArithmeticGrowth.polynomial_weight_1 k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h_loc_24055 : ArithmeticGrowth.coefficient_growth_factor_1 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * ArithmeticGrowth.real_place_factor_1 k s := by
        unfold ArithmeticGrowth.coefficient_growth_factor_1
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_1249
      have h_loc_21574 : (⌈(γ ↑i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ)⌉₊ : ℝ) / (Pol_100.sz k : ℝ) ≤
          γ ↑i + 2 * ArithmeticGrowth.degree_constant_3 k + 1 / (Pol_100.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * ArithmeticGrowth.degree_constant_3 k + 1 / (Pol_100.sz k : ℝ)) * (Pol_100.sz k : ℝ) =
            (γ ↑i + 2 * ArithmeticGrowth.degree_constant_3 k) * (Pol_100.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hlo_118.ne'
        rw [div_le_iff₀ hlo_118, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hlo_118.le)).le
      refine polynomial_parameter_estimate_1 (k : ℝ) (Pol_100.sz k : ℝ) (ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1)) * h12) heC h_ne_zero_1184 h_le_322 h_ne_zero_1249 h_loc_11197 h_loc_24055 hi.2.1
        (h_le_1296 i i.isLt) h_loc_21574 ?_
      refine weighted_degree_sum_bound _ (k : ℝ) (Pol_100.sz k : ℝ) _ (ArithmeticGrowth.real_place_factor_1 k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => matrix_condition_of_ring_condition ↑i f) hK0.le hlo_118 (by linarith) h_ne_zero_1249 h_mem_219 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold ArithmeticGrowth.polynomial_family_evaluation_bound_1 ArithmeticGrowth.polynomial_growth_factor
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ne_zero_1184, -, h_ne_zero_1249, -⟩ := complex_transform_two_sided_bound k s (↑i + 1) hk (by omega) (by omega)
      have hb : ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1) - 2 * ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1 - 1) - 4 *
          ArithmeticGrowth.real_place_factor_1 k s ≤ ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1) :=
          by linarith
      exact finite_degree_sum_bound _ (k : ℝ) (ArithmeticGrowth.polynomial_weight_1 k s (↑i + 1)) _ (ArithmeticGrowth.real_place_factor_1 k s)
          (fun f => g ↑i f)
        (fun f => matrix_condition_of_ring_condition ↑i f) hK0.le hcpos.le hb h_ne_zero_1249 h_mem_219
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end ExplicitBounds_1.FinitePolynomialData
