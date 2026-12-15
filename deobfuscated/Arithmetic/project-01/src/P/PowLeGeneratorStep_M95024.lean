import P.IntegralMatrixWitness_M46906
import P.ExistsIntegralRepresentative_M10496
import P.ExistsOfIndependentPowersAndDet_M90862
import P.NumberFieldPolynomialBoundHolds_M93010
import P.ModularSizeMulLe_M66370

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open NumberField Module w_arith.V.is_adapted_family w_arith.V.is_adapted_family.dedekind_ideal_condition_11 w_arith.V.EffectiveForm_1.FiniteIndexData
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem pairing_log_height_bound (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      lie_hom_of_commutator y ≤ derivation_finset_prod m + (2 * (d : ℝ) * (primitiveElementConstant_1 d : ℝ) + d) * number_field_log_bound F := by
  have exists_bihomogeneous_coordinates := number_field_polynomial_bound_holds_6
  obtain ⟨θ, f, Δ, co, hT⟩ := number_field_polynomial_hypothesis_holds_1 F d hd
  have hD : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hK : lie_hom_of_commutator θ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.hθ
  have hΔ : derivation_finset_prod Δ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.derivation_prod_le_log_bound
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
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
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_829 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := commutator_bound_of_mul exists_bihomogeneous_coordinates y h_ne_zero_829
  rw [hd, log_height_int_cast exists_bihomogeneous_coordinates] at h1
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    intro a _
    have r1 := modular_norm_add exists_bihomogeneous_coordinates (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : derivation_finset_prod (co x a % (Δ * m)) ≤ derivation_finset_prod (Δ * m) := by
      apply integer_product_bound_mono
      have hn := Int.emod_nonneg (co x a) h_ne_zero_1160
      have hl := Int.emod_lt (co x a) h_ne_zero_1160
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have add_le_mul_add_div := integer_height_mul_le Δ m
    have mul_pow_add_sq_le := height_pow_le_mul exists_bihomogeneous_coordinates θ a
    have polynomial_comparison : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have hB : 0 ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    have := arithmetic_product_nonneg Δ; have := arithmetic_product_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have h2 := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ hB h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have exists_normalized_moment_derivative : ((d : ℝ) - 1) * derivation_finset_prod Δ ≤ d * derivation_finset_prod Δ := by nlinarith [arithmetic_product_nonneg Δ]
  have h_loc_1026 : (d : ℝ) * derivation_finset_prod Δ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_loc_16294 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_loc_20489 : (d : ℝ) ≤ d * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem pairing_degree_quartic_bound (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant_1 d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant_1]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem exists_bounded_representative (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ lie_hom_of_commutator y ≤ derivation_finset_prod m + 81 * ((d : ℝ) + 1) ^ 4 * number_field_log_bound F := by
  obtain ⟨y, hy, hle⟩ := pairing_log_height_bound d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ number_field_log_bound F := zero_le_one.trans (one_le_number_field_log_bound_1 number_field_polynomial_bound_holds_6)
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

theorem IntegralMatrixEstimates.integral_arithmetic_map : IntegralMatrixWitness place_selection_height_inequality := by
  intro a G G' exists_square_parameter_configuration ζ φ _ _ d A g C hg h_mem_990
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (polynomial_family_size_le_quartic g).trans (pow_le_generator_step exists_square_parameter_configuration g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have h_loc_23712 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_loc_10879 : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg h_loc_23712 2, pow_nonneg h_loc_23712 3, pow_nonneg h_loc_23712 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans h_loc_10879
  refine exists_integral_representative number_field_polynomial_bound_holds_6 (witt_variable_renaming_of_polynomial_bounds number_field_polynomial_bound_holds_6 arithmetic_polynomial_relation_holds_1)
    (auxiliary_mv_polynomial number_field_polynomial_bound_holds_6) d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) + 1) ^ 4)
    (exists_bounded_representative d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (h_mem_990.trans h_loc_10879) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have con_105 : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end w_arith.V.CoprimeSumHypotheses
