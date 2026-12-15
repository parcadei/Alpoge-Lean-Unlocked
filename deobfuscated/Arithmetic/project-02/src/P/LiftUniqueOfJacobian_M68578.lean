import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open IntermediateField
open scoped NNReal Classical

namespace ValuationEmbedding

theorem rat_eq_zero_of_value_lt_one {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : AbsoluteValueExtensionPoint L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem valuation_sub_lt_one {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem lift_unique_of_jacobian {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : TrivialPolynomialReduction L t) (b : AbsoluteValueExtensionPoint L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : weighted_value_condition_1 b τ ρ) (h' : weighted_value_condition_1 b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := valuation_sub_lt_one b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (rat_eq_zero_of_value_lt_one b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end ValuationEmbedding

set_option maxHeartbeats 2000000 in
open ValuationEmbedding in
theorem integral_matrix_restriction_principle : integral_matrix_size_bound := by
  intro intermediate_field_matrix_condition_8 scale_dominates_family L Ω _ _ _ t hB τ φ hφ
  have signed_level_action_growth_bounds := scale_dominates_family.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => lift_unique_of_jacobian hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := signed_level_action_growth_bounds.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨h_loc_11649, π, hsurj, -, hlg, eval2_smul_of_is_homogeneous, hK⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents N
  letI := h_loc_11649
  set is_term_binary_nat : N.1 := ⟨t, ht⟩ with h_loc_4764
  set h_loc_14903 : N.1 := ⟨τ, hτ⟩ with h_le_6668
  have hnc : ∀ c : L, is_term_binary_nat ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have exc_101 : is_term_binary_nat ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := intermediate_field_matrix_condition_8.continuous_polynomial_eq L N.1 is_term_binary_nat hnc
  set X : Frame L N.1 := ⟨is_term_binary_nat, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : AbsoluteValueExtensionPoint L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.exists_residue_specialization (π b) h_loc_14903 ∧ (m : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 := by
    intro b
    have hu := (signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have h_loc_12596 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.finrank_le_sum_local_contributions 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold eta_100 at e
        have : (0 : ℝ) < P.valuation_pow_degree_le_of_total_degree_le x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.valuation_pow_degree_le_of_total_degree_le x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → h_loc_14903 = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.finrank_le_sum_local_contributions 1 h →
        P.finrank_le_sum_local_contributions (-K0 - 1) (D s / s) → X.K P = K0 → eta_100 (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.exists_residue_specialization P h_loc_14903 ∧ (m : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 := by
      intro s h K0 hs0 h_loc_487 hh hw hK0 hls
      refine ⟨P.valuation_pow_degree_le_of_total_degree_le s, ?_, ?_⟩
      · have hreg : X.exists_residue_specialization P (h * (D s / s)) = 0 := by
          apply intermediate_field_matrix_condition_8.polynomial_algebra_condition_6 L N.1 X P
          have := Place_1.place_bound_const_mul P intermediate_field_matrix_condition_8.intermediate_field_polynomial_condition_holds_6 hh hw
          rw [hK0]; convert this using 1; ring
        have exh_100 : X.exists_residue_specialization P (X.D s / s) = (P.valuation_pow_degree_le_of_total_degree_le s : L) := intermediate_field_matrix_condition_8.polynomial_algebra_condition_2 L N.1 X P s hs0
        rw [h_loc_487, add_mul, (intermediate_field_matrix_condition_8.field_algebra_condition_23 L N.1 X P _ _ 0).1, (intermediate_field_matrix_condition_8.field_algebra_condition_23 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at exh_100
        rw [exh_100]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := is_term_binary_nat⁻¹ with h_arg_579
      have hs0 : s ≠ 0 := inv_ne_zero exc_101
      have hDs : D s / s = -s := by
        rw [h_arg_579, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : eta_100 (b.1 (s : Ω)) = 1 := by
        rw [h_arg_579, show ((is_term_binary_nat⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold eta_100 at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.valuation_pow_degree_le_of_total_degree_le s with hm
      have h_loc_24055 : (m : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 := by rw [← hls, hlg b s]
      have h_loc_7200 := hKX b
      rw [hi] at h_loc_7200
      have h_le_6180 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = ((-m - 1 : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := by
          push_cast; rw [h_loc_7200]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-is_term_binary_nat * h_loc_14903 - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ h_le_6180 hls
      · rw [hDs, h_arg_579]; field_simp; ring
      · apply h_loc_12596
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place_1.filtration_iff_le_valuation P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [Place_1.valuation_neg P intermediate_field_matrix_condition_8.intermediate_field_polynomial_condition_holds_6]; omega
    ·
      set s : N.1 := is_term_binary_nat - algebraMap L N.1 c with h_arg_579
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [h_arg_579, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : eta_100 (b.1 (s : Ω)) = 1 := hc
      set m := P.valuation_pow_degree_le_of_total_degree_le s with hm
      have h_loc_24055 : (m : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ eta_100 (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold eta_100 at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold eta_100
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have h_loc_7200 := hKX b
      rw [min_eq_left hbt] at h_loc_7200
      have h_le_6180 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = ((m - 1 : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := by
          push_cast; rw [h_loc_7200]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * h_loc_14903 - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ h_le_6180 hls
      · rw [hDs]; field_simp; ring
      · apply h_loc_12596
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place_1.filtration_iff_le_valuation P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, Place_1.valuation_exponent_inv_3 P intermediate_field_matrix_condition_8.intermediate_field_polynomial_condition_holds_6 hs0]; omega
  choose m hm using loc
  set transform_root_certificate := Function.surjInv hsurj with h_le_4639
  set r : Place_1 L N.1 → ℚ := fun P => φ (transform_root_certificate P) * m (transform_root_certificate P) with hr
  have hres : ∀ P, (r P : L) = X.exists_residue_specialization P h_loc_14903 := fun P => by
    have e := (hm (transform_root_certificate P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have computability_principle_3 : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have h_loc_7355 : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N := fun b => by
    rw [computability_principle_3 b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, h_mem_2436⟩ := intermediate_field_matrix_condition_8.finite_field_subset_condition_1 L N.1 X h_loc_14903
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra h_loc_14536
    apply hP
    have := hS0 P h_loc_14536
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : Place_1 L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have h_loc_554 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, h_loc_7355 b]
  rw [h_loc_554]
  refine ⟨(eval2_smul_of_is_homogeneous ψ).1, ?_⟩
  rw [(eval2_smul_of_is_homogeneous ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have h_loc_4255 : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact h_mem_2436
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast h_loc_4255
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
