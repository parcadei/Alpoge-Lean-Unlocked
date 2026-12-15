import P.LogResidueNormAndArithmeticBounds_M47644

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open NumberField w_arith.translated_modular_norm

variable {F : Type} [Field F] [NumberField F]

private theorem max_one_house_pos (x : F) : 0 < max 1 (house x) :=
  lt_max_of_lt_left one_pos

private theorem max_one_mul_le {u v : ℝ} (wed_100 : 0 ≤ v) :
    max 1 (u * v) ≤ max 1 u * max 1 v :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) wed_100 (zero_le_one.trans (le_max_left _ _)))

private theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (max_one_house_pos _).ne' (max_one_house_pos _).ne']
  refine Real.log_le_log (max_one_house_pos _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans
    (max_one_mul_le (house_nonneg _))

private theorem abs_norm_le_house_pow (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

private theorem log_residue_norm_le (x : 𝓞 F) : log_residue_norm x ≤ lie_hom_of_commutator x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm derivation_finset_prod lie_hom_of_commutator
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((abs_norm_le_house_pow x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem prime_norm_bound_holds_1 : log_residue_norm_and_arithmetic_bounds := fun _ _ _ x y => ⟨modular_size_mul_le x y, log_residue_norm_le x⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
