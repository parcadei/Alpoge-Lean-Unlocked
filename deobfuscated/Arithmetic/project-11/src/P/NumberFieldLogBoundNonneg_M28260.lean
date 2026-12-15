import P.LogResidueNorm_M68960
import P.ModularSizeMulLe_M64882
import P.ExistsSmallNonzeroIdealElement_M82500
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open _root_.NumberField Module

private theorem number_field_log_bound_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ w_arith.translated_modular_norm.number_field_log_bound F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem exists_bounded_root_of_unity_twist {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound
        F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator (y * ζ ^ r) ≤ log_residue_norm y / finrank ℚ F + r * w_arith.translated_modular_norm.number_field_log_bound F ∧
      w_arith.translated_modular_norm.lie_hom_of_commutator α ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y / r + finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h_le_8600 := number_field_log_bound_nonneg F
  have hN := (norm_le_finrank_mul y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (log_residue_norm y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have h_loc_21209 : ∀ w, (r : ℝ) * g w = log_residue_norm y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have h_loc_2493 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (log_residue_norm y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, sum_log_infinite_places_eq_log_norm y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, prime_measure_eq_1, hζ⟩ := exists_small_nonzero_ideal_element_2 (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, h_loc_2493, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast prime_measure_eq_1
  have h_lt_290 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have h_loc_18820 : ∀ w, Real.log (w (ζ : F)) ≤ w_arith.translated_modular_norm.number_field_log_bound F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (h_lt_290 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, h_loc_345⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (w_arith.translated_modular_norm.number_field_log_bound F + g w) := ⟨_, fun _ ↦ rfl⟩
  have h_lt_505 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [h_loc_345]
    exact sub_nonpos.2 (h_loc_18820 w)
  have h_loc_19898 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h_lt_505 w)
  have h_loc_9272 : log_residue_norm ζ = finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * w_arith.translated_modular_norm.number_field_log_bound F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [h_loc_345]; ring
    rw [← sum_log_infinite_places_eq_log_norm ζ prime_measure_eq_1, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h_loc_2493, ← Finset.sum_mul, hm, add_zero]
  have h_loc_24938 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ h_loc_19898 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (h_lt_505 w)).trans_eq (one_mul _)
  have h_loc_23497 : log_residue_norm ζ ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := by
    rw [h_loc_9272]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ h_loc_19898 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have h_loc_13497 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 prime_measure_eq_1)
  have h_loc_10595 : Real.log |(s : ℝ)| = log_residue_norm ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, h_loc_13497, h_loc_10595 ▸ h_loc_23497, ?_, ?_⟩
  · refine height_le_of_archimedean_bounds _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le h_le_8600)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (h_lt_290 w) r)),
      Real.log_mul hwy.ne' (pow_pos (h_lt_290 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (h_loc_18820 w) hr'.le
    rw [mul_add, h_loc_21209] at h
    linear_combination h
  · refine height_le_of_archimedean_bounds _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le h_le_8600)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← h_loc_13497, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have h_loc_174 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have h_loc_15409 : Real.log (w (α : F)) = log_residue_norm ζ - Real.log (w (ζ : F)) := by
      rw [← h_loc_10595, ← hw, Real.log_mul (h_lt_290 w).ne' h_loc_174.ne']
      ring
    have h_loc_18451 : -g w ≤ w_arith.translated_modular_norm.lie_hom_of_commutator y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - log_residue_norm y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination log_absolute_value_le_height y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp h_loc_174, h_loc_15409, h_loc_9272]
    linear_combination h_loc_24938 w + h_loc_18451 + h_le_8600 + h_loc_345 w

end ExplicitBounds_1.NumberFieldIdeals_2
