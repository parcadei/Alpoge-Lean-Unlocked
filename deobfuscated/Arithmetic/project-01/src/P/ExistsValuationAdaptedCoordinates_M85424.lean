import P.PrimePowerWindowBounds_M24030
import P.ExistsDiscriminantLogBound_M58041
import P.LeIterateSuccOfPowBound_M15217
import P.PolynomialParameterBoundOfPowLe_M42530
import P.ArithmeticPolynomialPrinciple_M35633
import P.NumberFieldPolynomialConditionHolds_M47933

set_option autoImplicit false

namespace FiniteMatrixOperators
open NumberField Module w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (tower_1)

theorem prime_window_le_iterate {G : ℕ → ℕ} (h : Num_100 G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem prime_power_window_iterate_2 {G : ℕ → ℕ} (h : Num_100 G) : Num_100 G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (prime_window_le_iterate h b)⟩

theorem quotient_size_mono_1 {E G : ℕ → ℕ} (h : FieldPointFunctor.polynomial_log_height_bound E) (le : ∀ g, E g ≤ G g) : ExplicitInequalities_1.multi_index_number_field_polynomial_condition G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 abv_100 =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 abv_100).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((vojta_conjecture_holds_2 F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem place_bound_reduction {E G : ℕ → ℕ} (h : FieldPointFunctor.polynomial_log_height_bound E) (hG : Num_100 G) (le : ∀ g, E g ≤ G g) :
    ExplicitInequalities_1.degree_coefficient_bounds ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  ExplicitInequalities_1.arithmetic_polynomial_condition_holds_11 vojta_conjecture_holds_2 _ _ ⟨prime_power_window_iterate_2 (prime_power_window_iterate_2 hG), fun _ => le_rfl⟩
    (ExplicitInequalities_1.arithmetic_polynomial_bound_holds_6 vojta_conjecture_holds_2 ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11 _ _ ⟨prime_power_window_iterate_2 hG, fun _ => le_rfl⟩
      (quotient_size_mono_1 h fun g => (le g).trans (prime_window_le_iterate hG g)) (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift_2 _ _ ⟨hG, fun _ => le_rfl⟩)
      (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_holds_1 _ _ ⟨hG, fun _ => le_rfl⟩))

def exists_valuation_adapted_coordinates (g : ℕ) : ℕ := tower_1 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((exists_valuation_adapted_coordinates^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem tower_monotone (k : ℕ) {a b : ℕ} (h : a ≤ b) : tower_1 k a ≤ tower_1 k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem ackermann_prime_power_window : Num_100 exists_valuation_adapted_coordinates :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (tower_monotone 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem degree_coefficient_bounds_size : ExplicitInequalities_1.degree_coefficient_bounds size :=
  place_bound_reduction (FieldPointFunctor.polynomial_log_height_bound_of_uniform_bounds number_field_extension_property_4 _ FieldPointFunctor.arithmetic_polynomial_principle) ackermann_prime_power_window fun _ => Nat.le_add_right _ _

theorem packing_bound_le_pow_two (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * recursive_complexity_bound B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * log_discriminant F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [recursive_complexity_bound, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem exists_polynomial_of_mem_empty_span_power {G : ℕ → ℕ} (h : ExplicitInequalities_1.degree_coefficient_bounds G) : NumberFieldPolynomials_2.degree_coefficient_bounds G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq => (h n σ ν B β ρ h1 h2 F x v ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (packing_bound_le_pow_two _ F))

theorem polynomial_bound_of_size : NumberFieldPolynomials_2.degree_coefficient_bounds size fun n d => size n * d ^ (size n + 1) := exists_polynomial_of_mem_empty_span_power degree_coefficient_bounds_size

end FiniteMatrixOperators
