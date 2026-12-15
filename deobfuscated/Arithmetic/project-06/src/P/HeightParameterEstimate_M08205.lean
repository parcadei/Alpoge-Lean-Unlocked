import P.ExistsLipschitzRemainder_M97119
import P.LogResidueNormNonneg_M68802
import P.IteratedGrowthBound_M71186

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open NumberField Module TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.valuation_criterion_reduction ProperIntegralVariety
open AbcStatement_1 (tower_1)

private theorem height_parameter_estimate_1 {X T Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + ((d * T : ℕ) : ℝ) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [Nat.cast_mul, mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem effective_vojta_combined_bound {X Z T : ℕ → ℕ → ℕ} (h : effective_vojta_conjecture (fun g j _ => X g j + Z g j) fun g j d L =>
    X g j * (d * (1 + Real.log d) ^ X g j + L) + d + (d * T g j : ℕ)) :
    effective_vojta_conjecture (fun g j _ => X g j + (Z g j + T g j + 1)) fun g j d L =>
      (X g j + (Z g j + T g j + 1) : ℕ) * (d * (1 + Real.log d) ^ (X g j + (Z g j + T g j + 1)) + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T' D hh hc hD =>
    (hb c T' D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    have : X g j + Z g j ≤ X g j + (Z g j + T g j + 1) := by omega
    exact ⟨H, hH, ⟨hd.trans this, hc.trans (Nat.pow_le_pow_right two_pos this)⟩, hz⟩
  · refine le_trans (le_of_eq ?_) (height_parameter_estimate_1 (X := X g j) (T := T g j + 1) Module.finrank_pos (log_abs_discr_nonneg_2 F) (by omega))
    push_cast
    ring

theorem vojta_bound_of_local_arithmetic (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) {G₀ c : ℕ → ℕ} (h_loc_9701 : vojta_conjecture G₀)
    (h : uniform_error_condition (fun g _ => c g) fun g d L => c g * (d * (1 + Real.log d) ^ c g + L)) : finite_exceptional_set_condition := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := number_field_valuation_product_condition.exists_lipschitz_remainder hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_9701 h k V K A p D hK hA
    hD ε hε
  obtain ⟨Z, int_109, h_le_452⟩ := hg {c g}
  refine ⟨c g, Z, int_109, fun h_loc_24946 legendre_parameter number_field_log_bound h_loc_4966 h_loc_10252 h_le_8600 => ?_⟩
  obtain ⟨C, hC⟩ := h_le_452 h_loc_24946 legendre_parameter number_field_log_bound h_loc_4966 h_loc_10252 h_le_8600
  refine ⟨c g * finrank ℚ k + max C 0, fun F _ _ _ P hP T j => (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ c g := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h_lt_325 := div_nonneg (log_abs_discr_nonneg_2 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ c g = u at hu ⊢
  have he : (c g : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      c g * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have mem_of_coeff_mem := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu h_lt_325))
  rw [he, add_mul]
  linarith

private theorem exists_finite_support_partition {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

private theorem exists_discriminant_log_bound {d B : ℕ} {C C' ℓ : ℝ} (hd : 0 < d) (hℓ : 0 ≤ ℓ) :
    C * ((1 + Real.log d) ^ B + ℓ) + max C' 0 ≤ (max C 0 + max C' 0) * 2 ^ B * Real.log (2 * d) ^ B * (1 + ℓ) := by
  have h0 := Real.log_natCast_nonneg d
  have h1 : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have h2 := pow_le_pow_left₀ (by linarith) h1 B
  have h3 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ (by linarith)
  rw [mul_assoc _ ((2 : ℝ) ^ B), ← mul_pow, mul_assoc]
  generalize (2 * Real.log (2 * d)) ^ B = u at h2
  generalize (1 + Real.log d) ^ B = t at h2 h3
  have h4 : t + ℓ ≤ u * (1 + ℓ) := by nlinarith
  have h5 : C * (t + ℓ) ≤ max C 0 * (u * (1 + ℓ)) := mul_le_mul (le_max_left _ _) h4 (by linarith) (le_max_right _ _)
  have abv_100 : max C' 0 ≤ max C' 0 * (u * (1 + ℓ)) := le_mul_of_one_le_right (le_max_right _ _) (by linarith)
  rw [add_mul]
  linarith

theorem finite_number_field_of_local_conditions (hW : finite_support_of_divisor_place_condition) (hU : local_number_field_condition) (hS : fiber_sum_absolute_value_condition) (h : finite_exceptional_set_condition) :
    finite_number_field_condition_6 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨B, Z₀, h_le_8020, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  obtain ⟨Z, int_109, h_arg_7786, analytic_continuity_21⟩ := exists_proper_closed_superset hU D Z₀ h_le_8020
  refine ⟨B, Z, int_109, fun S h_loc_24946 number_field_log_bound legendre_parameter h_loc_4966 h_le_8600 h_loc_10252 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H h_loc_24946 legendre_parameter (fun _ => number_field_log_bound) h_loc_4966 h_loc_10252 (fun _ => h_le_8600)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨(max C₀ 0 + max C 0) * 2 ^ B, fun F _ _ _ P hP => ?_⟩
  have hfin := hW k V D number_field_log_bound h_le_8600 F P fun hx => hP (analytic_continuity_21 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    exists_finite_support_partition (n := fun w : Place_1 F => w.log_residue_norm) hfin log_residue_norm_nonneg
      (fun w => ∃ v ∈ S, w.height_one_prime_extension_condition v) (fun w => ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v) fun w => by simp
  have hT := hC₀ F P (fun hx => hP (h_arg_7786 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => number_field_log_bound F P w - w.log_residue_norm)] at hT
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have h_loc_23298 : (∑ w ∈ T₁, w.log_residue_norm) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _) ((hC F T₁ hT₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  have hlo_101 := exists_discriminant_log_bound (B := B) (C := C₀) (C' := C) (Module.finrank_pos (R := ℚ) (M := F))
    (div_nonneg (log_abs_discr_nonneg_2 F) (Nat.cast_nonneg (finrank ℚ F)))
  change h_loc_24946.height_1 P + (∑ᶠ w, number_field_log_bound F P w) / finrank k F ≤
    (∑ᶠ (w : Place_1 F) (_ : ∀ v ∈ S, ¬ w.height_one_prime_extension_condition v), min (number_field_log_bound F P w) w.log_residue_norm) / finrank k F + ε * legendre_parameter.height_1 P + _
  linarith

end w_arith.V.number_field_polynomial_2
