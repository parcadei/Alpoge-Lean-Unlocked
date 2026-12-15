import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace not_genus_rank_bound_of_lt_one_1

theorem discr_eq_one_of_finrank_one (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem log_height_shifted_power_lower_bound (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem square_denominator_shifted_power (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end not_genus_rank_bound_of_lt_one_1

theorem number_field_absolute_value_bound_14 : place_bound_hypothesis := by
  intro hb h_diff_78 g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := h_diff_78 n r α β B hn hF
  set β' := max β 0 with hβ'
  have h_lt_1095 : β' < 1 := max_lt hβ one_pos
  have h_le_4557 : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have adj_101 : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, wed_100, huv, hsq, hM⟩, -⟩ :=
    hb.radical_subfield (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have h_le_1280 : T + 1 ≤ logHeight₁ z := by
    have := not_genus_rank_bound_of_lt_one_1.log_height_shifted_power_lower_bound u n hn
    linarith
  have h_loc_8439 : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at h_le_1280
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, exists_weighted_homogeneous_monic_relation, h_loc_19600⟩ := hb.subfield_of_power_mem z 2 two_pos
  have h_ne_zero_1249 : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact h_loc_8439 (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (exists_weighted_homogeneous_monic_relation.trans hr) (by exact_mod_cast wed_100) h_ne_zero_1249
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [homogeneous_pullback_comparison, map_ofNat])
  have hd := not_genus_rank_bound_of_lt_one_1.log_abs_discr_nonneg_2 F
  have hlo_102 : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [not_genus_rank_bound_of_lt_one_1.discr_eq_one_of_finrank_one F h1] at hlo_102
    rw [h1] at h_loc_19600
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at hlo_102
    push_cast at h_loc_19600
    nlinarith
  · have hq := hb.defining_polynomial F θ z hgen hθ (not_genus_rank_bound_of_lt_one_1.square_denominator_shifted_power u n hsq) h2
    rw [h2] at h_loc_19600
    push_cast at h_loc_19600
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq h_le_4557
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left h_le_1280 (by linarith)
    nlinarith [abs_nonneg s]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
