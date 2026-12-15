import P.IntegerInvariantNonneg_M95934
import P.IntegralPowerBasisRelation_M68901
import P.MonicSpecializationBound_M93626
import P.OneLeNumberFieldLogBound_M81874
import P.NumberFieldLogBoundNonneg_M28071

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open NumberField Module
open ArithmeticCoefficients (pairing_degree_bound NumberFieldPresentation exists_number_field_presentation)

theorem exists_number_field_presentation_1 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPresentation F d θ f Δ co :=
  exists_number_field_presentation F d hd

theorem exists_small_congruent_integer (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ w_arith.derivation_finset_prod m + C * w_arith.translated_modular_norm.number_field_log_bound F := by
  refine ⟨2 * d * pairing_degree_bound d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := exists_number_field_presentation_1 F d hd
  have hθ : w_arith.translated_modular_norm.lie_hom_of_commutator θ ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F :=
      hT.log_height_le_of_place_bound
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.mul_eq_sum_support_product x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w_arith.translated_modular_norm.lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w_arith.derivation_finset_prod Δ + w_arith.derivation_finset_prod m + d * w_arith.translated_modular_norm.lie_hom_of_commutator θ := by
    intro a _
    have hr : w_arith.derivation_finset_prod (co x a % (Δ * m)) ≤ w_arith.derivation_finset_prod (Δ * m) := by
      refine integer_product_bound_mono ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ h_ne_zero_1160)]
      exact_mod_cast (Int.emod_lt _ h_ne_zero_1160).le
    have ten_101 : (a : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator θ ≤ d * w_arith.translated_modular_norm.lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (integer_invariant_nonneg θ)
    linarith [modular_norm_add (co x a % (Δ * m)) (θ ^ (a : ℕ)), integer_height_mul_le Δ m,
      ExplicitBounds_1.NumberFieldIdeals_2.height_pow_le_mul θ a]
  have hsum := height_sum_le_add_card _ _ (by positivity [arithmetic_product_nonneg Δ, arithmetic_product_nonneg m, integer_invariant_nonneg θ]) h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have height_ratio_le := ExplicitBounds_1.NumberFieldIdeals_2.translated_norm_rank_bound (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, ExplicitBounds_1.NumberFieldIdeals_2.log_height_int_cast] at height_ratio_le
  have hΔ : w_arith.derivation_finset_prod Δ ≤ pairing_degree_bound d * w_arith.translated_modular_norm.number_field_log_bound F :=
      hT.bound_trans
  have hD : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := one_le_number_field_log_bound_1
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [arithmetic_product_nonneg Δ, mul_le_mul_of_nonneg_left hΔ has_matrix_derivative_at_ratio, mul_le_mul_of_nonneg_left hθ has_matrix_derivative_at_ratio]

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
