import P.HeightBoundOfLogEstimate_M57689
import P.TowerMonoRight_M64282

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition field_tower_condition_3

namespace prime_field_condition_13
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem scaled_affine_error_le {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem height_pair_log_bound (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : polynomial_submodule_integrality_condition.bombieri_lang_height_condition_1 E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := le_of_scaled_product_le (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1
    (add_le_of_product_bound (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (ArithmeticPolynomials_1.pair_height_nonneg P y)
  · exact scaled_affine_error_le (hT g _) hA (hE g _) Module.finrank_pos (ArithmeticPolynomials_1.log_abs_discr_nonneg_2 F)
      (real_log_le_binary_log_add_one _)

theorem extension_bound_of_monotone (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : exceptional_or_normalized_height_le_error (fun g => faltings_coset_bound E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    exceptional_or_normalized_height_le_error (faltings_coset_bound E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 abv_100 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 abv_100 F x hx hxb).imp (w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition.exceptional_mono_1 (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (ArithmeticPolynomials_1.log_abs_discr_nonneg_2 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end prime_field_condition_13

theorem prime_field_condition_4 : LogarithmicHeights_1.prime_field_condition_13 := by
  intro hT
  have hB : ∀ a β, 1 ≤ degree_growth_bound a β := fun a β => by unfold degree_growth_bound; exact one_le_tower _ (by norm_num)
  have mono : Monotone genus_bound_2 := fun a b hab => by
    unfold genus_bound_2
    exact NaturalArithmetic.tower_mono_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold genus_degree_height_condition number_field_tower_condition_1 intermediate_field_condition_3
  dsimp only
  exact ⟨height_bound_of_log_estimate (S := fun g => size (depth g)) (C := fun g => size (count_1 g + 1)) (N := fun g => genus_positive_bound g)
      (T := fun g d => degree_growth_bound (g + 1 + d) (genus_depth_size_bound g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    prime_field_condition_13.height_pair_log_bound (S := fun g => size (depth g)) (C := fun g => size (count_1 g + 1)) (N := fun g => genus_positive_bound g)
      (T := fun g d => degree_growth_bound (g + 1 + d) (genus_depth_size_bound g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    prime_field_condition_13.extension_bound_of_monotone mono fun g => (hT g 0).2.2.2⟩

end w_arith.LogarithmicHeights_1
