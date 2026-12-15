import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem log_abs_discr_nonneg_3 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem height_inequality_of_degree_bound {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (h_ne_zero_1195 : b ≤ b') (hL : 0 ≤ L) (h_loc_13903 : L ≤ (2 * d - 2) * h + d ^ 2) (exists_normalized_moment_derivative : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (hlo_102 : (2 * r - 2) * h ≤ b * L + c) (h_loc_1577 : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right h_ne_zero_1195 hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have abv_100 : H ≤ r * h := by rw [h_loc_1577]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left abv_100 hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem quadratic_bound_fails_below_one (fix : number_field_valuation_condition_6) (local_orbit_comparison : field_coordinate_relations) (h_arg_5690 : number_field_place_condition)
    (eventually_exists_algebraic_model : paired_integrals_finite_place_condition) (geometric_reduction_of_scalar_tower : shafarevich_finiteness_2) (exists_quartic_pairing_form : number_field_local_bound_6) {a b B : ℝ} (hb : b < 1) :
    ¬ genus_rank_bound 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) local_orbit_comparison.1 hF
  have h_ne_zero_1146 : 0 ≤ max b 0 := le_max_right _ _
  have h_lt_1146 : max b 0 < 1 := max_lt hb one_pos
  have h_ne_zero_1195 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, height_cons_one_le_sum, wed_100, hsq, hM⟩, -⟩ := h_arg_5690 ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, h_loc_19442, iN, θ, hθ, hgen, exists_weighted_homogeneous_monic_relation, hh⟩ := eventually_exists_algebraic_model u 2 two_pos
  have h_loc_12629 : (v : F) ≠ 0 := by exact_mod_cast height_cons_one_le_sum
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have abv_100 : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have h_le_85 := congrArg (fun q : ℚ => (q : F)) wed_100
    push_cast at h_le_85
    rw [map_sub, map_pow, aeval_X, map_ofNat, abv_100, h_le_85]
  have key := hc F θ v exists_weighted_homogeneous_monic_relation h_loc_12629 heq
  have hL := log_abs_discr_nonneg_3 F
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right h_ne_zero_1195 hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := geometric_reduction_of_scalar_tower F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right h_ne_zero_1146 hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg h_ne_zero_1146 hu0
    nlinarith
  · have hD := exists_quartic_pairing_form F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD h_ne_zero_1146
    nlinarith

theorem odd_degree_bound_fails_below_one (fix : number_field_valuation_condition_6) (local_orbit_comparison : field_coordinate_relations) (h_arg_5690 : number_field_place_condition)
    (eventually_exists_algebraic_model : paired_integrals_finite_place_condition) (geometric_reduction_of_scalar_tower : shafarevich_finiteness_2) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ genus_rank_bound (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := local_orbit_comparison.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (theta_quartic_addition_formula.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have h_ne_zero_1146 : 0 ≤ max b 0 := le_max_right _ _
  have h_lt_1146 : max b 0 < 1 := max_lt hb one_pos
  have h_ne_zero_1195 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, height_cons_one_le_sum, wed_100, hM⟩ := h_arg_5690 (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, h_loc_19442, iN, θ, hθ, hgen, exists_weighted_homogeneous_monic_relation, hh⟩ := eventually_exists_algebraic_model z r (by omega)
  have h_loc_12629 : (v : F) ≠ 0 := by exact_mod_cast height_cons_one_le_sum
  have heq : (v : F) ^ 2 = aeval θ (theta_quartic_addition_formula.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← wed_100, map_pow, eq_ratCast]
  have key := hc F θ v exists_weighted_homogeneous_monic_relation h_loc_12629 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := height_inequality_of_degree_bound h_ne_zero_1146 h_lt_1146 h_ne_zero_1195 (log_abs_discr_nonneg_3 F)
    (geometric_reduction_of_scalar_tower F θ hgen) (by exact_mod_cast exists_normalized_moment_derivative) (by exact_mod_cast exists_weighted_homogeneous_monic_relation) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem number_field_valuation_obstruction : number_field_place_condition_3 := by
  intro fix local_orbit_comparison h_arg_5690 eventually_exists_algebraic_model geometric_reduction_of_scalar_tower exists_quartic_pairing_form b hb a B
  exact ⟨quadratic_bound_fails_below_one fix local_orbit_comparison h_arg_5690 eventually_exists_algebraic_model geometric_reduction_of_scalar_tower exists_quartic_pairing_form hb,
    fun r hr => odd_degree_bound_fails_below_one fix local_orbit_comparison h_arg_5690 eventually_exists_algebraic_model geometric_reduction_of_scalar_tower hb r hr⟩

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
