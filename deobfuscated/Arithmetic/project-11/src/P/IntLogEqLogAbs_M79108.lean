import P.GraphCoordinates_M05058
import P.OneLeTorsionComplexity_M94612

section

noncomputable section
namespace ExplicitBounds_1.PolynomialSubstitution_21
open w_arith w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace Liouville

theorem product_size_le_add (u v : ℤ) : w_arith.derivation_finset_prod (u * v) ≤ w_arith.derivation_finset_prod u + w_arith.derivation_finset_prod v := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem int_log_eq_log_abs {c : ℤ} (h : c ≠ 0) : w_arith.derivation_finset_prod c = Real.log |(c : ℝ)| := by
  unfold w_arith.derivation_finset_prod
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem integer_derivation_eq_zero {c : ℤ} (h : |c| ≤ 1) : w_arith.derivation_finset_prod c = 0 := by
  unfold w_arith.derivation_finset_prod
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem integer_height_le_log {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : w_arith.derivation_finset_prod c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem integer_height_le_mul_log {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    w_arith.derivation_finset_prod c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact integer_height_le_log (one_le_pow₀ hX) h

theorem torsion_action_nonneg_1 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ CompatibleTorsionAction Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_norm (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ CompatibleTorsionAction Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact torsion_action_nonneg_1 Φ

theorem abs_coeff_rename_le_binary_norm (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ CompatibleTorsionAction Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact abs_coeff_le_norm Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact torsion_action_nonneg_1 Φ

theorem coeff_rename_last_eq_zero (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem abs_lift_coeff_le_torsion_weight (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ CompatibleTorsionAction Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((lift_binary_equation Φ j).coeff d : ℝ)| ≤ CompatibleTorsionAction Φ := by
  simp only [lift_binary_equation, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [coeff_rename_last_eq_zero, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact abs_coeff_rename_le_binary_norm Φ d

theorem weighted_support_eq {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem total_degree_le_weighted_degree {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := weighted_support_eq h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem lift_binary_equation_total_degree_le {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (lift_binary_equation Φ j).totalDegree ≤ δ := by
  unfold lift_binary_equation
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (total_degree_le_weighted_degree ha hb h)

theorem exists_pow_dvd_eval_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : exists_partial_specialization_lift Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ exists_partial_specialization_lift Φ 0 y := by
  have he : exists_partial_specialization_lift Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [exists_partial_specialization_lift, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have has_matrix_derivative_at_ratio : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at eva_108
    exact eva_108 rfl
  have hw := weighted_support_eq h (MvPolynomial.mem_support_iff.1 hd)
  rw [has_matrix_derivative_at_ratio, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_support_eq h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem exists_pow_dvd_eval_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : exists_partial_specialization_lift Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ exists_partial_specialization_lift Φ x 0 := by
  have he : exists_partial_specialization_lift Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [exists_partial_specialization_lift, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have exists_normalized_moment_derivative : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at eva_108
    exact eva_108 rfl
  have hw := weighted_support_eq h (MvPolynomial.mem_support_iff.1 hd)
  rw [exists_normalized_moment_derivative, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_support_eq h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem weighted_pair_height_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weighted_pair_height a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_left_le_weighted_pair_height_pow {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ weighted_pair_height a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ weighted_pair_height a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem abs_right_le_weighted_pair_height_pow (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ weighted_pair_height a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ weighted_pair_height a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem height_pow_le_abs_eval_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : exists_partial_specialization_lift Φ 0 y ≠ 0) :
    weighted_pair_height a b 0 y ^ (δ : ℝ) ≤ |(exists_partial_specialization_lift Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := exists_pow_dvd_eval_zero_left hb h y hm
  have hX : weighted_pair_height a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold weighted_pair_height
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |exists_partial_specialization_lift Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|exists_partial_specialization_lift Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem height_pow_le_abs_eval_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : exists_partial_specialization_lift Φ x 0 ≠ 0) :
    weighted_pair_height a b x 0 ^ (δ : ℝ) ≤ |(exists_partial_specialization_lift Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := exists_pow_dvd_eval_zero_right ha h x hm
  have hX : weighted_pair_height a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold weighted_pair_height
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |exists_partial_specialization_lift Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|exists_partial_specialization_lift Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem weighted_parameter_inequality {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h_loc_15676 : a + b < δ)
    (h_le_3772 : δ ≤ k) (h_le_2489 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (h_arg_14305 : (δ : ℝ) * μ ≤ a * K + e)
    (weight_difference_bound : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (derivation_compatibility_transform a b δ + β))
    (hN : degree_exponent_condition a b δ k K e μ) (hC : DifferentialHypotheses (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Data_1 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : exists_partial_specialization_lift Φ x y ≠ 0) (coefficient_norm_4 : 1 ≤ CompatibleTorsionAction Φ) (h_loc_16021 : (J₀ : ℝ) + 1 ≤ Real.log (weighted_pair_height a b x y))
    (hQ : (Q : ℝ) * Real.log (CompatibleTorsionAction Φ) ≤ Real.log (weighted_pair_height a b x y))
    (h_le_7995 : 1 + Real.log (CompatibleTorsionAction Φ) ≤ Real.log (weighted_pair_height a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (wed_100 : |((![x, y] i : ℤ) : ℝ)| = weighted_pair_height a b x y ^ (wt a b i))
    (h_loc_7353 : |(exists_partial_specialization_lift Φ x y : ℝ)| ≤ weighted_pair_height a b x y ^ ((δ : ℝ) - derivation_compatibility_transform a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, h_mem_1673⟩ : ∃ X, X = weighted_pair_height a b x y := ⟨_, rfl⟩
  have h_loc_23044 : |(x : ℝ)| ≤ X ^ a := h_mem_1673 ▸ abs_left_le_weighted_pair_height_pow b ha x y
  have h_loc_20036 : |(y : ℝ)| ≤ X ^ b := h_mem_1673 ▸ abs_right_le_weighted_pair_height_pow a hb x y
  have h_loc_24386 : 0 ≤ X := h_mem_1673 ▸ weighted_pair_height_nonneg a b x y
  rw [← h_mem_1673] at h_loc_16021 hQ h_le_7995 wed_100 h_loc_7353
  obtain ⟨prime_level, h_arg_560⟩ : ∃ prime_level, prime_level = Real.log X := ⟨_, rfl⟩
  rw [← h_arg_560] at h_loc_16021 hQ h_le_7995
  have h_ne_220 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_le_2044 : 1 ≤ prime_level := by linarith
  have h_le_233 : 0 ≤ prime_level := by linarith
  have h_lt_565 : 0 < X := by
    rcases h_loc_24386.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_arg_560
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_lt_565.le hc.le
    linarith
  have h_le_2136 : 0 ≤ Real.log (CompatibleTorsionAction Φ) := Real.log_nonneg coefficient_norm_4
  have h_le_3598 : w_arith.derivation_finset_prod x ≤ a * prime_level := h_arg_560 ▸ integer_height_le_mul_log hX1 h_loc_23044
  have h_le_8241 : w_arith.derivation_finset_prod y ≤ b * prime_level := h_arg_560 ▸ integer_height_le_mul_log hX1 h_loc_20036
  have h_lt_203 : 0 < |(exists_partial_specialization_lift Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h_le_4696 : 0 ≤ derivation_compatibility_transform a b δ := Real.sqrt_nonneg _
  have h_loc_17929 : |(exists_partial_specialization_lift Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact h_loc_7353.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have h_loc_11846 : w_arith.derivation_finset_prod (exists_partial_specialization_lift Φ x y) ≤ δ * prime_level := h_arg_560 ▸ integer_height_le_mul_log hX1 h_loc_17929
  have h_le_4430 : w_arith.derivation_finset_prod (exists_partial_specialization_lift Φ x y) ≤ ((δ : ℝ) - derivation_compatibility_transform a b δ - β) * prime_level := by
    rw [int_log_eq_log_abs hm, h_arg_560, ← Real.log_rpow h_lt_565]
    exact Real.log_le_log h_lt_203 h_loc_7353
  obtain ⟨B, h_le_2249⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← h_le_2249] at weight_difference_bound
  have h_loc_8678 : (δ : ℝ) ≤ B := by rw [h_le_2249]; exact_mod_cast le_max_left δ b
  have h_loc_7283 : (b : ℝ) ≤ B := by rw [h_le_2249]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_le_1512 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, h_loc_12285⟩ : ∃ J : ℝ, J = 4 * B * prime_level := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have h_loc_7132 : 0 < J := by rw [h_loc_12285]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have h_loc_4412 : J ≠ 0 := h_loc_7132.ne'
  have h_le_3128 : 3 * prime_level ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) h_le_233
    rw [h_loc_12285]
    linarith
  obtain ⟨s, module_condition_of_valuation_and_aut⟩ : ∃ s : ℝ, s = prime_level / J := ⟨_, rfl⟩
  obtain ⟨τ, h_diff_5⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => w_arith.derivation_finset_prod (graph_coordinates Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, h_le_6031⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have h_le_3003 : s * J = prime_level := by rw [module_condition_of_valuation_and_aut, div_mul_cancel₀ _ h_loc_4412]
  have h_le_7537 : ∀ l, τ l * J = w_arith.derivation_finset_prod (graph_coordinates Φ x y l) := fun l => by rw [h_diff_5, div_mul_cancel₀ _ h_loc_4412]
  have h_loc_8439 : graph_coordinates Φ x y 0 = x := rfl
  have coordinate_height_bound_one : graph_coordinates Φ x y 1 = y := rfl
  have hz2 : graph_coordinates Φ x y 2 = exists_partial_specialization_lift Φ x y := rfl
  have hzb : ∀ l, w_arith.derivation_finset_prod (graph_coordinates Φ x y l) ≤ B * prime_level := by
    intro l
    fin_cases l
    · exact h_le_3598.trans (mul_le_mul_of_nonneg_right (hab'.trans h_loc_7283) h_le_233)
    · exact h_le_8241.trans (mul_le_mul_of_nonneg_right h_loc_7283 h_le_233)
    · exact h_loc_11846.trans (mul_le_mul_of_nonneg_right h_loc_8678 h_le_233)
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_diff_5]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le
  obtain ⟨D, hD0, h_loc_19869, h_loc_9999⟩ := hN Φ hΦ
  have height_cons_one_le_sum : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h_loc_8803⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne height_cons_one_le_sum with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : graph_coordinates Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have exi_115 : ∀ j f, eval (graph_coordinates Φ x y) (signed_trivariate_family i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [signed_trivariate_family, eval_mul, eval_C, eval_X]
    rw [hzi, h_loc_8803]
  have h_loc_4436 : w_arith.derivation_finset_prod |(![x, y] i : ℤ)| = (wt a b i : ℝ) * prime_level := by
    rw [int_log_eq_log_abs (abs_ne_zero.2 height_cons_one_le_sum), Int.cast_abs, abs_abs, wed_100, Real.log_pow, h_arg_560]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans h_loc_7283
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_ne_zero_669 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [module_condition_of_valuation_and_aut]; exact div_nonneg h_le_233 h_loc_7132.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (h_le_4907 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [h_le_6031, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_loc_19072 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * prime_level / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = prime_level * ((wt a b i : ℝ) * K + e) -
        (prime_level * δ - w_arith.derivation_finset_prod (exists_partial_specialization_lift Φ x y)) * μ + J / k := by
      have h := h_le_7537 2
      rw [hz2] at h
      rw [h_le_6031, ← h_le_3003, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * prime_level / J)) * J = K * (wt a b i : ℝ) * prime_level := by
      rw [mul_assoc, div_mul_cancel₀ _ h_loc_4412]
      ring
    have g1 : prime_level * (e + 4 * B / k) ≤ prime_level *
        (μ * (derivation_compatibility_transform a b δ + β)) := mul_le_mul_of_nonneg_left weight_difference_bound h_le_233
    have g2 : w_arith.derivation_finset_prod (exists_partial_specialization_lift Φ x y) * μ ≤
        ((δ : ℝ) - derivation_compatibility_transform a b δ - β) * prime_level * μ := mul_le_mul_of_nonneg_right h_le_4430 hμ.le
    have h_le_4501 : J / k = prime_level * (4 * B / k) := by rw [h_loc_12285]; ring
    refine le_of_mul_le_mul_right ?_ h_loc_7132
    rw [e1, e2, h_le_4501]
    linarith
  have first_period_eq : x * y * exists_partial_specialization_lift Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have h_loc_3483 : w_arith.derivation_finset_prod (x * y * exists_partial_specialization_lift Φ x y * D) ≤ k * J := by
    have h1 := product_size_le_add (x * y * exists_partial_specialization_lift Φ x y) D
    have h2 := product_size_le_add (x * y) (exists_partial_specialization_lift Φ x y)
    have h3 := product_size_le_add x y
    have h4 : (k : ℝ) * (1 + Real.log (CompatibleTorsionAction Φ)) ≤ k * prime_level := mul_le_mul_of_nonneg_left h_le_7995 matrix_comparison_of_local_data.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have abv_100 : ((a : ℝ) + b + δ) * prime_level ≤ 2 * k * prime_level := mul_le_mul_of_nonneg_right h5 h_le_233
    have h7 : (k : ℝ) * (3 * prime_level) ≤ k * J := mul_le_mul_of_nonneg_left h_le_3128 matrix_comparison_of_local_data.le
    linarith
  obtain ⟨p, hp, h_loc_18412, hkp, hF⟩ := hC J (graph_coordinates Φ x y) (lift_binary_equation Φ) (signed_trivariate_family i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * exists_partial_specialization_lift Φ x y * D) (by linarith)
    (fun l => ⟨(h_le_7537 l).ge, by
      rw [h_diff_5]
      rw [div_le_iff₀ h_loc_7132]
      have := hzb l
      rw [h_loc_12285]
      linarith⟩)
    (fun j => ⟨⟨(lift_binary_equation_total_degree_le ha hb (by omega) hΦ.iso j).trans h_le_3772, fun d => by
      have h1 := integer_height_le_log coefficient_norm_4 (abs_lift_coeff_le_torsion_weight Φ coefficient_norm_4 d j)
      have h2 : (Q : ℝ) * w_arith.derivation_finset_prod ((lift_binary_equation Φ j).coeff d) ≤ Q * Real.log (CompatibleTorsionAction Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [lift_binary_equation, map_sub, eval_X, eval_rename]
      have bounded_integral_weighted_coeff : (graph_coordinates Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [bounded_integral_weighted_coeff]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [signed_trivariate_family]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(signed_trivariate_family i σ j f).coeff d| ≤ 1 := by
          simp only [signed_trivariate_family, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [integer_derivation_eq_zero h, mul_zero]
        exact h_loc_7132.le⟩, h_le_2489, by
        rw [exi_115]
        exact abs_pos.2 height_cons_one_le_sum, by
        rw [exi_115, h_loc_4436, h_loc_12285]
        have := mul_le_mul_of_nonneg_right hwB h_le_233
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, h_ne_zero_669, by
        rw [Fintype.sum_unique, exi_115, h_loc_4436]
        exact h_loc_19072⟩)
    first_period_eq h_loc_3483
  have hs0 : 0 ≤ s := by rw [module_condition_of_valuation_and_aut]; exact div_nonneg h_le_233 h_loc_7132.le
  have h_le_2088 : ∀ l, ∀ c : ℕ, w_arith.derivation_finset_prod (graph_coordinates Φ x y l) ≤ c * prime_level → τ l ≤ c * s := fun l c h => by
    rw [h_diff_5, module_condition_of_valuation_and_aut, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h_loc_7132).2 h
  obtain ⟨F, h_monic_9, h_mem_2387⟩ := h_loc_9999 i σ x y hσ hx hy hm p hp hkp h_loc_18412 s τ hs0 (h_le_4907 0) (h_le_2088 0 a h_le_3598)
      (h_le_4907 1)
    (h_le_2088 1 b h_le_8241) (h_le_4907 2) (h_le_2088 2 δ h_loc_11846)
  rw [← h_le_6031] at h_monic_9
  exact h_mem_2387 (hF F h_monic_9)

end Liouville

open Liouville in
theorem multivariate_polynomial_estimate_28 : polynomial_filtration_property_1 := by
  intro a b δ n k K J₀ Q e μ ha hab h_loc_15676 hG hN hC Φ hΦ x y hm hX
  obtain ⟨prime_measure_eq_4, h_le_3772, h_le_2489, hμ, h_arg_14305, weight_difference_bound⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h_loc_3015 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [exists_partial_specialization_lift])
  have coefficient_norm_4 : 1 ≤ CompatibleTorsionAction Φ := one_le_torsion_complexity h_loc_3015
  have h_le_2136 : 0 ≤ Real.log (CompatibleTorsionAction Φ) := Real.log_nonneg coefficient_norm_4
  have h_ne_zero_368 : (0 : ℝ) ≤ Q * Real.log (CompatibleTorsionAction Φ) := mul_nonneg (Nat.cast_nonneg _) h_le_2136
  have h_loc_10240 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have h_loc_16021 : (J₀ : ℝ) + 1 ≤ Real.log (weighted_pair_height a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (CompatibleTorsionAction Φ) ≤ Real.log (weighted_pair_height a b x y) := by linarith
  have h_le_7995 : 1 + Real.log (CompatibleTorsionAction Φ) ≤ Real.log (weighted_pair_height a b x y) := by linarith
  have h_diff_62 : 1 ≤ Real.log (weighted_pair_height a b x y) := by linarith
  have h_lt_565 : 0 < weighted_pair_height a b x y := by
    rcases (weighted_pair_height_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_diff_62
      linarith
  have hX1 : 1 < weighted_pair_height a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_lt_565.le hc
    linarith
  have h_le_4696 : 0 ≤ derivation_compatibility_transform a b δ := Real.sqrt_nonneg _
  have hlt : weighted_pair_height a b x y ^ ((δ : ℝ) - derivation_compatibility_transform a b δ - 1 / ((n : ℝ) + 1)) < weighted_pair_height a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (height_pow_le_abs_eval_zero_left ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (height_pow_le_abs_eval_zero_right ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have h_loc_12542 : weighted_pair_height a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine weighted_parameter_inequality ha hab h_loc_15676 h_le_3772 h_le_2489 hμ hβ h_arg_14305 weight_difference_bound hN hC hΦ hx0 hy0 hm coefficient_norm_4 h_loc_16021 hQ
        h_le_7995 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = weighted_pair_height a b x y ^ a
    rw [h_loc_12542, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have h_loc_4533 : weighted_pair_height a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine weighted_parameter_inequality ha hab h_loc_15676 h_le_3772 h_le_2489 hμ hβ h_arg_14305 weight_difference_bound hN hC hΦ hx0 hy0 hm coefficient_norm_4 h_loc_16021 hQ
        h_le_7995 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = weighted_pair_height a b x y ^ b
    rw [h_loc_4533, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end ExplicitBounds_1.PolynomialSubstitution_21
