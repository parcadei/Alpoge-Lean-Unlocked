import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open IntermediateField
open scoped NNReal

namespace ValuationFieldMap

theorem one_lt_of_exponent_neg_one {x : ℝ≥0} (h : eta_100 x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold eta_100 at h
  linarith

theorem ne_zero_and_lt_one_of_level_one {x : ℝ≥0} (h : eta_100 x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold eta_100 at h
  linarith

theorem val_102 (x : ℝ≥0) : eta_100 x⁻¹ = -eta_100 x := by
  simp [eta_100, Real.log_inv]

theorem exists_derivation_apply_eq_one_1 (cl : Bou_101) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : TrivialPolynomialReduction L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.integer_restriction L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.algebraic_field_condition_2 L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem valuation_algebra_map_le_one {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : AbsoluteValueExtensionPoint L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end ValuationFieldMap

open ValuationFieldMap in
theorem integral_matrix_valuation_principle : theta_embedding_of_polynomial_pair := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, h_le_6417, hdt⟩ := exists_derivation_apply_eq_one_1 cl ht
  refine ⟨d, h_le_6417, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := one_lt_of_exponent_neg_one hinf
    have exc_101 : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have h_loc_14607 : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have h_loc_18016 : eta_100 (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, val_102, hinf]
      norm_num
    obtain ⟨exh_100, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [h_le_6417]⟩)
      (inv_ne_zero exc_101) hbu (by rw [h_loc_14607])
    refine ⟨-t, exh_100, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_le_6417]) h_loc_14607 c hc
      refine ⟨ρ, by rw [h1, h_loc_18016, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (valuation_algebra_map_le_one b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := ne_zero_and_lt_one_of_level_one hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, eta_100] at hc₀
    have h_loc_14607 : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, h_le_6417, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨exh_100, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [h_le_6417]⟩) hu0 hbu (by rw [h_loc_14607])
    refine ⟨t - algebraMap L Ω c₀, exh_100, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [h_le_6417]) h_loc_14607 c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (valuation_algebra_map_le_one b c₀)
      exact absurd (one_lt_of_exponent_neg_one hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have eva_108 : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ eva_108]; exact hbu), b.2.1 _ eva_108] at hc
        simp [eta_100] at hc

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
