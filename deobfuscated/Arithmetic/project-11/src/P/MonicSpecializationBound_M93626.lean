import P.ExistsHomogeneousExtension_M82765
import P.HouseLeOfForallInfinitePlace_M34463
import P.CoeAevalIntermediateField_M61877
import P.AbsDiscriminantLeHousePow_M62845

section

noncomputable section

namespace ExplicitBounds_1.ArithmeticCoefficients

open NumberField ExplicitBounds_1.NumberFieldNorm_2 Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem one_le_number_field_log_bound_2 : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold w_arith.translated_modular_norm.number_field_log_bound
  linarith [Real.log_nonneg h]

private theorem abs_norm_le_house_pow_finrank (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← NumberFieldNorm_2.prod_embedding_norms_eq_abs_norm, ← NumberFieldNorm_2.card_embeddings_eq_finrank,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem minpoly_coeff_le_exp {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (stable_subspace_of_commuting_span : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [stable_subspace_of_commuting_span, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem house_aeval_derivative_le (θ : F) (f : ℤ[X]) {d : ℕ} (exists_weighted_homogeneous_monic_relation : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem log_size_le_cubic_mul {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (exh_100 : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    w_arith.derivation_finset_prod N ≤ 4 * (d + 1) ^ 3 * L := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le exists_normalized_moment_derivative (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have h_le_7457 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have h_diff_61 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_loc_20633 : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left exh_100 (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left exc_100 (by positivity : (0 : ℝ) ≤ d)]
  calc w_arith.derivation_finset_prod N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [h_le_7457]
        exact mul_le_mul_of_nonneg_left h_loc_20633 (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem monic_specialization_bound (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (h_monic_17 : f.Monic) (exists_weighted_homogeneous_monic_relation : f.natDegree = d)
    (scaled_root_bound : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * w_arith.translated_modular_norm.number_field_log_bound F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      w_arith.derivation_finset_prod Δ ≤ 4 * (d + 1) ^ 3 * w_arith.translated_modular_norm.number_field_log_bound F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have factorial_smul_divided_power : 0 < d := hd ▸ Module.finrank_pos
  have h_loc_16367 := NumberFieldNorm_2.linear_independent_powers d θ hind
  have h_inj_66 : aeval (θ : F) f = 0 := by rw [← NumberFieldNorm_2.coe_aeval_intermediate_field, scaled_root_bound]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    NumberFieldNorm_2.exists_integral_discr_factor d (θ : F) h_loc_16367 hd factorial_smul_divided_power f h_monic_17 exists_weighted_homogeneous_monic_relation h_inj_66
  have h_le_849 : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (NumberFieldNorm_2.power_basis_of_linear_independent d (θ : F) h_loc_16367 hd factorial_smul_divided_power).basis := by
    rw [NumberFieldNorm_2.power_basis_discr_eq d (θ : F) h_loc_16367 hd factorial_smul_divided_power f h_monic_17 exists_weighted_homogeneous_monic_relation h_inj_66, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    NumberFieldNorm_2.discr_relation_of_monic d θ h_loc_16367 hd factorial_smul_divided_power f h_monic_17 exists_weighted_homogeneous_monic_relation scaled_root_bound _ h_le_849⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (NumberFieldNorm_2.power_basis_of_linear_independent d (θ : F) h_loc_16367 hd factorial_smul_divided_power).basis
    rw [← h_le_849] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have h_loc_2879 := house_aeval_derivative_le (θ : F) f exists_weighted_homogeneous_monic_relation factorial_smul_divided_power
      (minpoly_coeff_le_exp hd _ f (NumberFieldNorm_2.minpoly_eq_map_of_degree d (θ : F) h_loc_16367 f h_monic_17 exists_weighted_homogeneous_monic_relation h_inj_66)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, NumberFieldNorm_2.coe_aeval_intermediate_field, hN]
    have hN' := abs_norm_le_house_pow_finrank (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, NumberFieldNorm_2.coe_aeval_intermediate_field, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) h_loc_2879 _)
    have h_loc_25190 : w_arith.derivation_finset_prod ((-1) ^ (d * (d - 1) / 2) * N) = w_arith.derivation_finset_prod N := by
      simp only [w_arith.derivation_finset_prod, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [h_loc_25190]
    exact log_size_le_cubic_mul factorial_smul_divided_power hH one_le_number_field_log_bound_2 hθ hN'

end ExplicitBounds_1.ArithmeticCoefficients
