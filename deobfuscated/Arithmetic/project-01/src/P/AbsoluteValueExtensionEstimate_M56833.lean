import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.PeriodConditionSmul_M12119
import P.ExistsComplexHomOfKerEq_M52892
import P.ExistsNumberFieldOfBoundedHeight_M11219

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Eff_100 NumberField Height Module ComplexTorusAction Finset

namespace field_bound_of_weighted_order

theorem exists_scalar_of_fixed_representative {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (wed_100 : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [wed_100, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem log_sum_union_le (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem computable_list_bound {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (list_complexity_bound_1 (polynomial_law_degree g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * matrix_dimension_bound_1 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * polynomial_law_degree g k d + 2) * computation_limit e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k d)) *
        (polynomial_law_degree g k d * (2 * matrix_dimension_bound_1 g) ^ 2) + polynomial_law_degree g k d ≤ height_degree_bound e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (list_complexity_bound_1 (polynomial_law_degree g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * matrix_dimension_bound_1 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * polynomial_law_degree g k d + 2) * computation_limit e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k d)) *
        (polynomial_law_degree g k d * (2 * matrix_dimension_bound_1 g) ^ 2) + polynomial_law_degree g k d
  have e : height_degree_bound e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem absolute_value_extension_estimate {η fL N2 M2 sc dedekind_weierstrass_of_integrality D h_loc_24977 slope h0 hn T lb : ℝ} (h_loc_230 : 0 ≤ η) (h_arg_8707 : 0 ≤ fL) (specialize_bivariate_coeffs_2 : fL ≤ D)
    (h_arg_8202 : 0 ≤ N2) (h_arg_6288 : 0 ≤ M2) (rational_scale_1 : 0 ≤ sc) (h_arg_12720 : 0 ≤ slope) (h_arg_10392 : 0 ≤ h_loc_24977) (h_arg_14201 : 0 ≤ dedekind_weierstrass_of_integrality)
    (h_arg_9051 : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * h_loc_24977 + 2) * (M2 + (dedekind_weierstrass_of_integrality * D + 2) * sc) * (D * N2) + D) (cubic_splitting_bound : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ exists_square_decomposition_of_quartic s1 s2 : ℝ, exists_square_decomposition_of_quartic ≤ 1 → s1 ≤ 2 * h_loc_24977 * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + dedekind_weierstrass_of_integrality * D + 1) → 1 + (exists_square_decomposition_of_quartic + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with complex_coordinates
  have h_le_3939 : 0 ≤ η' := by positivity
  set Q := (M2 + (dedekind_weierstrass_of_integrality * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have h_le_1611 : 0 ≤ sc * η' := by positivity
  have h_le_3307 : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg h_arg_6288 h_le_3939, mul_nonneg (by positivity : (0 : ℝ) ≤ dedekind_weierstrass_of_integrality * D + 1) h_le_1611]
  have h_le_7334 : η' * M2 + h0 + dedekind_weierstrass_of_integrality * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ dedekind_weierstrass_of_integrality * D)]
  set A := slope + 2 * h_loc_24977 + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) h_le_3307
  have relation_witness_subsets : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (dedekind_weierstrass_of_integrality * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [complex_coordinates, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right specialize_bivariate_coeffs_2 h_arg_8202) h_loc_230
    have step : A * Q ≤ A * (M2 + (dedekind_weierstrass_of_integrality * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right cubic_splitting_bound h_loc_230
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ h_loc_230]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun exists_square_decomposition_of_quartic s1 s2 hl hs1 det_eq_weight_two_minor => ?_⟩
  have d1 : s2 ≤ slope * Q := det_eq_weight_two_minor.trans (mul_le_mul_of_nonneg_left h_le_7334 h_arg_12720)
  have d2 : s1 ≤ 2 * h_loc_24977 * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * h_loc_24977 * Q + 2 * Q := by rw [hA]; ring
  linarith

end field_bound_of_weighted_order

open field_bound_of_weighted_order

theorem prime_criterion_of_integrality : ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → quadratic_height_growth → number_ring_condition_2 → sub_mem_of_theta_proportionality →
    uniform_prime_ideal_bound → field_bound_of_weighted_order := by
  intro unique field rules bound the_104 red integral_coordinate_specialization e C height_bound_of_log_estimate g k Γ X d t a η g₀ hgt i₀ hd fixed height h_arg_974
  have h_loc_230 : 0 ≤ η := height.1
  set N := 2 * matrix_dimension_bound_1 g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, matrix_dimension_bound_1]; ring⟩
  obtain ⟨h_loc_12923, h_arg_6769⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, matrix_dimension_bound_1]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, matrix_dimension_bound_1]; positivity
  have h_lt_1107 : 0 < h_loc_12923 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← h_arg_6769, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := polynomial_law_degree g k d with hD
  obtain ⟨rat, -, h_arg_3219⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := h_arg_3219 d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.preserves_edge_data (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [indexing_zero] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : is_etale_polynomial_presentation i (y j) (exi_109 N X.Ω (j • a₀)) := by
    have e : exi_109 N X.Ω (j • a₀) = (theta_series_summand N X.Ω · (j • a)) := funext fun b => by
      simp only [theta_series_summand, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with complex_coordinates
  have h_le_3939 : 0 ≤ η' := by positivity
  have finrank_span_aeval_le : number_field_sequence_condition y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (FiniteRelationWitnesses (Fin g) N) (theta_series_summand N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [complex_coordinates]
    field_simp
  have h_ne_zero_1235 : degree_threshold_2 e C d t ≠ 0 := by unfold degree_threshold_2; positivity
  have dvd : ((translated_frame_prime_degree_bound e C g N D + 2) * N ^ 2).factorial ∣ degree_threshold_2 e C d t := by
    unfold degree_threshold_2
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (translated_frame_prime_degree_bound e C g (2 * matrix_dimension_bound_1 g) (polynomial_law_degree g k' d) + 2) *
      (2 * matrix_dimension_bound_1 g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨period_condition_of_factorial_dvd, keep⟩ := the_104 g k Γ X (degree_threshold_2 e C d t) N (translated_frame_prime_degree_bound e C g N D) a N₀ even h_ne_zero_1235 dvd h_arg_974
  obtain ⟨h_arg_3323, h_arg_1462⟩ := bound e C g N D X.Ω a₀ L i y η' height_bound_of_log_estimate g₀ le_rfl four X.exi_130 hL' repr finrank_span_aeval_le period_condition_of_factorial_dvd
  set projection_bound_of_split_quotient : FiniteRelationWitnesses (Fin g) 8 → L := y 0 ∘ scale_relation_witnesses h_lt_1107 h_arg_6769
  have weighted_product_pos_and_bound : is_etale_polynomial_presentation i projection_bound_of_split_quotient (theta_coefficient 8 X.Ω) := by
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, infinite_place_bounds_1, funext fun b => ?_⟩
    rw [coefficient_eq_generic_point_value h_lt_1107 h_arg_6769 X.exi_130.1, hκ]
    rfl
  have h_loc_7254 : logHeight projection_bound_of_split_quotient ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have h_loc_6509 (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (h_arg_1462 j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (h_loc_6509 ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, scaled_ball_mean_le_integral, hx⟩ := exists_number_field_of_bounded_height_1 (α := Fin M) (y := fun j => y j) hL' μ₀ h_loc_6509
  obtain ⟨S₁, s₁, h_arg_5812⟩ := (integral_coordinate_specialization L).1 (FiniteRelationWitnesses (Fin g) 8) projection_bound_of_split_quotient
  obtain ⟨S₂, s₂, h_loc_16716⟩ := (integral_coordinate_specialization F).2.1
  have arith := absolute_value_extension_estimate (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((computation_limit e C g N D : ℕ) : ℝ)) (dedekind_weierstrass_of_integrality := 4 ^ g) (D := D) (h_loc_24977 := 64 ^ g)
    (slope := list_complexity_bound_1 D) (h0 := logHeight (y 0)) (hn := logHeight projection_bound_of_split_quotient)
    (T := (((list_complexity_bound_1 D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * computation_limit e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := height_degree_bound e C d t) h_loc_230 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) h_arg_3323 h_loc_7254
    (by push_cast; ring) (by exact_mod_cast computable_list_bound (by omega) (by omega))
  have eventually_uniform_galois_estimate : logHeight projection_bound_of_split_quotient ≤ height_degree_bound e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, projection_bound_of_split_quotient, weighted_product_pos_and_bound, ?_, eventually_uniform_galois_estimate⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (computable_list_bound (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨h_loc_21634, h_loc_8339⟩ := field_bound_of_weighted_order.exists_complex_hom_of_ker_eq i e'
    obtain ⟨h_loc_16651, h_loc_4991⟩ := field_bound_of_weighted_order.exists_complex_hom_of_ker_eq (i.comp f) e'
    have valuation_specialization_of_integral_generator : X.weighted_witt_matrix_condition σ (theta_series_summand N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, h_arg_2684, h₁⟩ := hy j
      obtain ⟨κ₂, h_arg_14143, h₂⟩ := (hx ⟨j, hj⟩).1
      refine exists_scalar_of_fixed_representative (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero h_arg_2684 ((map_ne_zero i).2 h_arg_14143)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun h_loc_4991 (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, h_loc_16716 p h_loc_16651 ι γ p₂' hγ]
    refine theta_reduction_of_prime_ideal red N₀ four rat.form p₂ hσ hγ (y := h_loc_21634 ∘ projection_bound_of_split_quotient) ?_ ?_ valuation_specialization_of_integral_generator
    · obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := weighted_product_pos_and_bound
      refine ⟨κ, infinite_place_bounds_1, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← h_loc_8339, RingHom.comp_apply]
    · intro b b' hb hb'
      exact h_arg_5812 p (ι.comp h_loc_21634) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (log_sum_union_le _ _).trans (add_le_add ((log_sum_union_le _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (FiniteRelationWitnesses (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have derivation_basis_independence_criterion : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) derivation_basis_independence_criterion s₁
      (s₂.trans (by rw [hμ, complex_coordinates] at scaled_ball_mean_le_integral; exact scaled_ball_mean_le_integral))
    linarith

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
