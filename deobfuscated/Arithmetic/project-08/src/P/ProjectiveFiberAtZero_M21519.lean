module
public import P.LocalOrderIndex_M95243
public import P.HeightMulLe_M99787

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma pos_log_finite_place_inv (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have com_102 : v.valuation F x⁻¹ = WithZero.exp (finite_place_order v x) := by
    rw [map_inv₀, finite_place_order, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', com_102,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ finite_place_order v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ finite_place_order v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma local_order_contribution_le_height (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [pos_log_finite_place_inv]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma height_sub_modular_constant (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := height_int_cast_1 (F := F) 1728
    norm_num at h
    exact h
  have h_loc_11598 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := height_sub_le_1 x 1728
  linarith

private lemma projective_fiber_at_zero (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (wed_100 : v.valuation F (m : F) ≠ 1) : 1 ≤ finite_place_order v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle wed_100
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [finite_place_order]
  omega

private lemma sum_bad_prime_norms_le_log (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_loc_19600 : ht (m : F) = log m := by
    have h := height_int_cast_1 (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((local_order_contribution_le_height (m : F)).trans h_loc_19600.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (wed_100 : v ∉ prime_support (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [mem_valuation_support_iff hm0] at wed_100
    exact not_not.1 wed_100
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ prime_support (m : F) := by
    intro v wed_100
    by_contra h
    exact wed_100 (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (finite_place_order v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        prime_support (m : F) := by
    intro v wed_100
    by_contra h
    exact wed_100 (by simp [finite_place_order, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with wed_100
  · have h := projective_fiber_at_zero v hm0 wed_100
    have h' : (1 : ℝ) ≤ ((max 0 (finite_place_order v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem number_field_height_estimate : weierstrass_height_condition_19 :=
  fun _ _ _ x m hm ↦ ⟨local_order_contribution_le_height x, height_sub_modular_constant x, sum_bad_prime_norms_le_log m hm⟩

end w_arith.Variants_1.is_surjective_mod_prime
