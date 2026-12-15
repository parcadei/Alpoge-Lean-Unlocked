module
public import P.IntermediateFieldHypothesis_M26425
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module ProperIntegralSchemeData

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

theorem arithmetic_ideal_sheaf_condition (h_loc_1609 : intermediate_number_field_extension_condition) (h_arg_5368 : intermediate_number_field_embedding_condition) :
    ideal_sheaf_condition_2 arithmetic_ideal_sheaf :=
  fun y => ⟨h_loc_1609 y, h_arg_5368 y⟩

private theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.logarithmicRadical_1 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem rational_scheme_point_criterion (h_arg_12479 : ideal_sheaf_condition_2 arithmetic_ideal_sheaf)
    (h_loc_2306 : ∀ i,
      rational_proper_integral_scheme.differential_divisor_condition arithmetic_ideal_sheaf 0 (top_differential_form_2 i))
    (h_loc_10044 : intermediate_number_field_degree_condition) (h_arg_10365 : intermediate_number_field_tower_condition) (h_arg_7869 : point_relations_of_stalk_value)
    (residue_pair_value_1 : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : rational_proper_integral_scheme.FieldValuedPoint F)
      (s : rational_proper_integral_scheme.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ rational_proper_integral_scheme.K s = base_field_element →
      P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ arithmetic_ideal_sheaf.support)
    (hRoot : intermediate_number_field_descent_condition) (h_le_7042 : intermediate_field_hypothesis_1) (h_arg_7634 : radical_add_log_discr_mono) :
    abc_field_inequality_of_scheme_condition := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have h_loc_6180 : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε h_loc_6180
  have h_loc_3309 : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, int_109, hB⟩ :=
    hV ℚ rational_proper_integral_scheme arithmetic_ideal_sheaf h_arg_12479 0 1 top_differential_form_2 h_loc_2306 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z int_109
  refine ⟨max ((1 + ε) * C) (Corollaries_1.polynomial_height f + Real.log 2), ?_⟩
  intro F _ _ exists_weighted_homogeneous_monic_relation x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := h_arg_10365 F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with h_arg_10529
  have hξ : algebraMap L F ξ = x := rfl
  have h_ne_zero_246 : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have h_loc_13027 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have h_loc_19600 : AbcStatement_1.ht x = AbcStatement_1.ht ξ := by rw [← hξ]; exact Corollaries_1.height_algebra_map ξ
  have hnn : 0 ≤ AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (logarithmic_radical_nonneg x) (div_nonneg (log_abs_number_field_discr_nonneg_1 F) (Nat.cast_nonneg _))
  have h_loc_3471 : AbcStatement_1.ht x ≤ (1 + ε) * (AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (Corollaries_1.polynomial_height f + Real.log 2) := by
    by_cases h_loc_3635 : P.pt ∈ Z
    · have hr := hf L P s hs h_loc_3635
      rw [hPx] at hr
      have hb := Corollaries_1.height_le_of_monic_root (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (Corollaries_1.polynomial_height f + Real.log 2)
      nlinarith
    · have h_loc_22298 := residue_pair_value_1 L P s ξ hs hPx h_ne_zero_246 h_loc_13027
      obtain ⟨hy, hz⟩ := h_arg_7869 L P s ξ hs hPx
      have h_le_6417 : finrank ℚ L ≤ d := by
        rw [← exists_weighted_homogeneous_monic_relation]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L h_le_6417 P h_loc_3635 h_loc_22298 ![1, ξ] ![1, ξ] hy hz
      have hc := h_loc_10044 L ξ h_ne_zero_246 h_loc_13027
      have ht := h_arg_7634 L F ξ h_ne_zero_246 h_loc_13027
      rw [hξ, exists_weighted_homogeneous_monic_relation] at ht
      simp only [discr_rat] at key
      have h_loc_11313 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have h_loc_15203 : AbcStatement_1.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (rational_proper_integral_scheme.M + 1) → L) /
          (finrank ℚ L : ℝ) = AbcStatement_1.ht ξ := by
        rw [h_loc_15203]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_le_7042 L ξ)
      have h_le_7456 : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          AbcStatement_1.ht ξ := by
        rw [h_loc_15203]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_le_7042 L ξ)
      rw [hH, h_le_7456] at key
      have h2 : (1 - ε') * AbcStatement_1.ht ξ ≤ AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [h_loc_3309] at h2
      have h3 : AbcStatement_1.ht ξ ≤ (1 + ε) * (AbcStatement_1.logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h_loc_6180] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (Corollaries_1.polynomial_height f + Real.log 2)
      nlinarith
  exact h_loc_3471

theorem number_field_reduction (s₁ : intermediate_field_hypothesis_4) (s₂ : number_field_adjoin_condition)
    (s₃ : tower_intermediate_field_condition) (s₄ : intermediate_field_extension_condition)
    (s₅ : intermediate_arithmetic_specialization_condition) (s₆ : tower_intermediate_field_embedding_condition)
    (s₇ : tower_intermediate_field_degree_condition) (s₈ : intermediate_field_tower_condition)
    (h_arg_11703 : tower_intermediate_field_descent_condition) (h_arg_12370 : point_relations_of_stalk_value) (h_arg_9882 : tower_intermediate_field_height_condition)
    (s₁₂ : intermediate_number_field_adjoin_condition) (h_arg_11433 : intermediate_field_hypothesis_1) (h_arg_10266 : radical_add_log_discr_mono) :
    abc_field_inequality_of_scheme_condition :=
  have h_loc_5482 : standard_chart_coordinate_section := s₄ (s₃ s₁)
  rational_scheme_point_criterion (arithmetic_ideal_sheaf_condition (s₂ s₁) (s₅ s₁ h_loc_5482)) (s₆ h_loc_5482)
    (s₈ (s₇ h_loc_5482)) (h_arg_11703 s₁) h_arg_12370 (h_arg_9882 h_loc_5482) (s₁₂ s₁) h_arg_11433 h_arg_10266

end w_arith.V.SchemeSetting_1
