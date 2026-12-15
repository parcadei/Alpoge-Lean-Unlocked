module
public import P.GaloisExtensionCondition_M27534

@[expose] public section

namespace w_arith.AbelianHeights_1

open NumberField Module

theorem galois_condition_of_number_field_1 (h : log_norm_different_bound) :
    galois_extension_condition_1 := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have h_ne_191 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_loc_11721 : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw eva_108 hnot =>
    hS w hw eva_108 (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, eva_108⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_ne_191 h_loc_11721
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_loc_3154 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_loc_10630 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_loc_21774 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have h_loc_16514 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_loc_3154]
    push_cast
    ring
  have h_loc_8655 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [h_loc_16514, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_le_4945 : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [h_loc_21774] at key
  push_cast at key
  rw [h_loc_8655, h_loc_21774]
  push_cast
  have h_loc_7831 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_loc_10630
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left h_le_4945 (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem galois_condition_of_number_field (h₁ : galois_extension_condition_4) (h₂ : trace_divisibility_of_different_condition)
    (h₃ : galois_descent_condition_1) (h₄ : galois_extension_condition_2) (h₅ : galois_extension_condition)
    (h₆ : galois_number_field_condition_3) (h₇ : galois_action_condition) : galois_extension_condition_1 :=
  galois_condition_of_number_field_1 (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end w_arith.AbelianHeights_1
