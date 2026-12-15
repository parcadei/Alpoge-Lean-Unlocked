import P.ProjectiveImageCriterion_M41258
import P.PolynomialParameterBoundOfPowLe_M26105
import P.OneLeLogarithmicFieldHeight_M39189
import P.TwoLeDegreeExponentialBound_M50822
import P.LinearIndependenceHolds_M32013

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Module IsDedekindDomain IntegralPoints_1.invariant_pair_family
open scoped nonZeroDivisors
open AllDegreesForm_1 (logarithmic_field_height degree_exponential_bound ideal_estimate_linear_independence linear_independence_holds two_le_degree_exponential_bound degree_bound_le_exp_height
  one_le_logarithmic_field_height)
variable {F : Type} [Field F] [NumberField F]

theorem exists_bounded_principal_multiple {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * logarithmic_field_height F + r w) := by
  obtain ⟨u, hu, hb⟩ := ideal_estimate_linear_independence F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right two_le_degree_exponential_bound (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right degree_bound_le_exp_height (Real.exp_pos _).le

theorem exists_integral_power_denominator {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (exc_101 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (AbcStatement_1.ht t + m * prime_support_weight S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (AbcStatement_1.ht t + m * prime_support_weight S + m * (2 * logarithmic_field_height F) - Real.log (max 1 (w t))) := by
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold prime_support_weight
  obtain ⟨σ, h_arg_14565⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := finite_norm_product_le_exp S exc_101
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have h_loc_15339 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_arg_12842⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((relative_function_degree v t + m - 1) / m) = b := ⟨_, rfl⟩
  have dedekind_bound_of_eliminant := rounded_norm_product_bound S t m
  rw [h_arg_12842] at dedekind_bound_of_eliminant
  have h_ne_zero_212 : Ideal.absNorm b ≠ 0 := by
    rw [← h_arg_12842, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_loc_15339 v)
  have hb : b ≠ ⊥ := fun h0 => h_ne_zero_212 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_arg_14565, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_loc_15339 v))).symm
  have h_loc_18338 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ relative_function_degree v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast dedekind_bound_of_eliminant
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_6100 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * AbcStatement_1.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_loc_18338
  rw [h_arg_14565]
  obtain ⟨u, valuation_polynomial_data, hu0, huw⟩ := exists_bounded_principal_multiple hb
    (fun w => (AbcStatement_1.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (h_le_6100.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← h_arg_12842] at valuation_polynomial_data
  obtain ⟨x, hx⟩ := exists_integral_power_multiple hm hS valuation_polynomial_data
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem invariant_pair_family_exists : invariant_pair_family := by
  intro m F _ _ S t Y hm height_pair_one hS hY
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h_loc_14677 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := height_pair_one w.embedding; rwa [w.norm_embedding_eq] at this
  have exc_101 : t ≠ 0 := fun h0 => by
    have := h_loc_14677 (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ prime_support_weight S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) has_matrix_derivative_at_ratio.le
  have hfe := one_le_logarithmic_field_height (F := F)
  have hh : 0 ≤ AbcStatement_1.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := exists_integral_power_denominator exc_101 hm hS
  have h_loc_22842 : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have h_loc_23584 : 0 ≤ m * prime_support_weight S := by positivity
  have height_linear_forms_le : m * prime_support_weight S + m * (2 * logarithmic_field_height F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h_loc_21095 : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (AbcStatement_1.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, h_loc_20391⟩ := infinite_place_power_estimate_1 h_loc_14677 exc_101 hu0 hx h_loc_21095
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [h_loc_14677 w]) (by linarith [h_loc_14677 w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [h_loc_14677 w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh h_loc_23584)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have frame_sub_ne_zero : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [frame_sub_ne_zero]
  clear hw height_linear_forms_le h_loc_23584
  generalize (m : ℝ) * Y = Z at h_loc_22842 h_loc_21095 hnorm ⊢
  generalize AbcStatement_1.ht t = h at hh h_loc_21095 hnorm h_loc_20391 ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (h_loc_21095 w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((h_loc_21095 w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, h_le_2626, hmw⟩ := exists_bounded_principal_multiple hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, h_loc_8932⟩ := linear_independence_holds F (c₂ * u ^ (m - 1)) x hx0
  have h_loc_9115 : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at h_loc_9115
  generalize c₂ * u ^ (m - 1) - c * x = mem_subfield_of_algebraic_sequence at h_loc_9115 h_loc_8932
  have hρ : degree_exponential_bound F ≤ Real.exp (2 * Z) := by
    linarith [degree_bound_le_exp_height (F := F), two_le_degree_exponential_bound (F := F),
      Real.exp_le_exp.2 (show 2 * logarithmic_field_height F ≤ 2 * Z by linarith)]
  have height_ratio_le : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have h_loc_1683 : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, mem_subfield_of_algebraic_sequence, m0, hx, hx0, hu0, h_le_2626, h_loc_9115, (w_arith.F.height_le_of_infinite_places x _ (by linarith) hwx).trans (by linarith), ?_,
    w_arith.F.height_le_of_infinite_places u1 _ (by linarith) fun w => ?_, w_arith.F.height_le_of_infinite_places mem_subfield_of_algebraic_sequence _ (by linarith) fun w => ?_,
    (w_arith.F.height_le_of_infinite_places m0 _ (by linarith) h_loc_1683).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (w_arith.F.height_le_of_infinite_places u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - mem_subfield_of_algebraic_sequence * u := by rw [h_loc_9115]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (mem_subfield_of_algebraic_sequence : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (mem_subfield_of_algebraic_sequence : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((h_loc_8932 w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 height_ratio_le)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((h_loc_1683 w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (h_loc_8932 w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [AllDegreesForm_1.log_residue_norm, le_div_iff₀ has_matrix_derivative_at_ratio]
    refine le_trans (by linarith) (h_loc_20391.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end w_arith.IntegralPoints_1.AllDegrees_1
