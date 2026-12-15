module
public import P.ExistsBoundedPrescribedNorms_M07251
public import P.LeJumpOfLeIterate_M54223
public import P.PolynomialBoundOfSectionGenerators_M47186
public import P.DedekindBoundOfNumberRingCondition_M76820
import all P.DedekindBoundOfNumberRingCondition_M76820

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1
open w_arith.V.EffectiveForm_1

namespace w_arith.scalar_extension_condition_1

private theorem prime_power_window_aux_bounds {G : ℕ → ℕ} (hG : Num_100 G) (g d : ℕ) :
    jump_1^[4] G (g + d) * G^[30] (g + d) * ((genus_dimension g).factorial + 1) ≤ jump_1^[6] G (g + d) := by
  have hH := hG.prime_power_window_iterate_jump_1 5
  have h1 : jump_1^[4] G (g + d) ≤ (jump_1^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.le_jump_iterate_of_le (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (jump_1^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ jump_1 G (g + d) := hG.le_jump_of_le_iterate (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.le_jump_iterate_of_le (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.step_succ_le_step (hH.factorial_mul_exp_pow_le (genus_dimension_le_iterate_add_five hH (hH.hei_100 0 (Nat.le_add_right g d))))
  exact hG.le_jump_succ_of_le_iterate (by norm_num) (hH.mat_101 (hH.up (hH.mat_101 h1 h2) (by norm_num)) h3)

theorem height_one_bound_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (h : polynomial_growth_condition_7 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    effective_shafarevich_bound g d (jump_1^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_loc_12597, h_ne_165, hsize⟩ := exists_prime_superset_weight_le (genus_dimension g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    algebraic_closure_tower_bound hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_loc_12597 h)
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h.exists_bounded_prescribed_norms (X := ApproximateRootTranslations.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) h_ne_165 ⟨J, e, he⟩
  have projection_intertwines_matrix : bounded_extension_condition_2 F K (8 * g - 8)
      ((jump_1^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * prime_set_weight F S')) :=
    lie_bracket_eq_zero_of_ne.toBoundedSectionGenerators.polynomial_bound_of_section_generators hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine projection_intertwines_matrix.mono ?_
  have h1 := one_le_prime_set_weight S'
  have h2 := one_le_prime_set_weight S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.one_le_log_norm_discr_sum (i := 29)
  have exh_100 : 1 + Real.log (genus_dimension g).factorial ≤ (((genus_dimension g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (genus_dimension g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((jump_1^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * prime_set_weight F S')
      ≤ (jump_1^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((genus_dimension g).factorial + 1 : ℕ) : ℝ) * prime_set_weight F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right exh_100 (by linarith))
    _ = ((jump_1^[4] G (g + d) * G^[30] (g + d) * ((genus_dimension g).factorial + 1) : ℕ) : ℝ) * prime_set_weight F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (prime_power_window_aux_bounds hG g d)) (by linarith)

end w_arith.scalar_extension_condition_1
