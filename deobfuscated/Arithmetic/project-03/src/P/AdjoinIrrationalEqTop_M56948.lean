module
public import P.SequenceBound_M61491
public import P.HeightMulLe_M31838
public import P.IntegerRingExtensionProperty_M31153

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Height AbcStatement_1

private theorem adjoin_irrational_eq_top {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem dedekind_intermediate_field_property_1 : dedekind_height_condition_35 := by
  intro hS K _ _ x hK hx
  obtain ⟨h_loc_2879, D, hD, hint, h_loc_20087⟩ := hS K x
  set H := mulHeight₁ x with h_arg_11003
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul h_loc_20087 ((norm_embedding_le_house x φ).trans h_loc_2879) (norm_nonneg _)
      (by linarith)
  have hdisc := integer_ring_extension_property K _ (H ^ 2) (one_le_pow₀ hH) hint
    (adjoin_irrational_eq_top hK hy) hbound
  have h_le_6254 : Real.log H = 2 * ht x := by
    rw [h_arg_11003, mul_height_eq_exp_height, hK, Real.log_exp]
    norm_num
  have h_loc_12261 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, h_loc_12261, h_le_6254, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end Corollaries_1.ArithmeticHeights_1
