import P.IntegralMatrixWitness_M04338
import P.ExistsIntegralRepresentative_M38008
import P.TotalDegreeXLeOne_M83430
import P.ExistsNumberFieldPresentation_M85350

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem pairing_log_height_bound (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      lie_hom_of_commutator y ≤ w_arith.derivation_finset_prod m + (2 * (d : ℝ) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + d) * number_field_log_bound
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := height_bound_with_error.is_adapted_family.exists_number_field_presentation_1 F d hd
  have hD : 1 ≤ number_field_log_bound F := height_bound_with_error.is_adapted_family.one_le_number_field_log_bound_1
  have hK : lie_hom_of_commutator θ ≤ (ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F := hT.log_height_le_of_place_bound
  have hΔ : w_arith.derivation_finset_prod Δ ≤ (ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F := hT.bound_trans
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mul_eq_sum_support_product x, e2, hy]
    ring
  have h_ne_zero_829 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := NumberFieldIdeals_2.translated_norm_rank_bound y _ h_ne_zero_829
  rw [hd, NumberFieldIdeals_2.log_height_int_cast] at h1
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w_arith.derivation_finset_prod Δ + w_arith.derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    intro a _
    have r1 := height_bound_with_error.is_adapted_family.modular_norm_add (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : w_arith.derivation_finset_prod (co x a % (Δ * m)) ≤ w_arith.derivation_finset_prod (Δ * m) := by
      apply height_bound_with_error.is_adapted_family.integer_product_bound_mono
      have hn := Int.emod_nonneg (co x a) h_ne_zero_1160
      have hl := Int.emod_lt (co x a) h_ne_zero_1160
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have add_le_mul_add_div := height_bound_with_error.is_adapted_family.integer_height_mul_le Δ m
    have mul_pow_add_sq_le := NumberFieldIdeals_2.height_pow_le_mul θ a
    have polynomial_comparison : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (height_bound_with_error.is_adapted_family.integer_invariant_nonneg θ)
    linarith
  have hB : 0 ≤ w_arith.derivation_finset_prod Δ + w_arith.derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    have := height_bound_with_error.is_adapted_family.arithmetic_product_nonneg Δ; have := height_bound_with_error.is_adapted_family.arithmetic_product_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (height_bound_with_error.is_adapted_family.integer_invariant_nonneg θ)
    linarith
  have h2 := height_bound_with_error.is_adapted_family.height_sum_le_add_card Finset.univ _ hB h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have exists_normalized_moment_derivative : ((d : ℝ) - 1) * w_arith.derivation_finset_prod Δ ≤ d * w_arith.derivation_finset_prod Δ := by nlinarith [height_bound_with_error.is_adapted_family.arithmetic_product_nonneg Δ]
  have h_loc_1026 : (d : ℝ) * w_arith.derivation_finset_prod Δ ≤ d * ((ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_loc_16294 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * ((ArithmeticCoefficients.pairing_degree_bound d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_loc_20489 : (d : ℝ) ≤ d * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem pairing_degree_quartic_bound (d : ℕ) :
    2 * (d : ℝ) * (ArithmeticCoefficients.pairing_degree_bound d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [ArithmeticCoefficients.pairing_degree_bound]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem exists_bounded_representative (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ lie_hom_of_commutator y ≤ w_arith.derivation_finset_prod m + 81 * ((d : ℝ) + 1) ^ 4 * number_field_log_bound F := by
  obtain ⟨y, hy, hle⟩ := pairing_log_height_bound d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ number_field_log_bound F := zero_le_one.trans (height_bound_with_error.is_adapted_family.one_le_number_field_log_bound_1 (F := F))
  gcongr
  exact pairing_degree_quartic_bound d

private theorem polynomial_family_size_le_quartic (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem pow_le_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, h_le_3110⟩, exists_strip_exp_power⟩ := h
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := h_le_3110 x
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ G b := h_le_3110 b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := exists_strip_exp_power b

theorem IntegralMatrixEstimates.integral_arithmetic_map : IntegralMatrixWitness ArithmeticPolynomials.place_selection_height_inequality := by
  intro a G G' exists_square_parameter_configuration ζ φ _ _ d A g C hg h_mem_990
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (polynomial_family_size_le_quartic g).trans (pow_le_generator_step exists_square_parameter_configuration g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have h_loc_23712 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_loc_10879 : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg h_loc_23712 2, pow_nonneg h_loc_23712 3, pow_nonneg h_loc_23712 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans h_loc_10879
  refine ArithmeticPolynomials.exists_integral_representative height_bound_with_error.is_adapted_family.number_field_ideal_condition_25
    height_bound_with_error.is_adapted_family.number_field_finite_index_condition d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (exists_bounded_representative d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (h_mem_990.trans h_loc_10879) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have con_105 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
