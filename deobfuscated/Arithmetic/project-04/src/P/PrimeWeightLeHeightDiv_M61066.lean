module
public import P.PrimeSetHeight_M06402

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma log_height_eq_order (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      ((max 0 (-finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finite_place_order]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have com_102 : v.valuation F x = WithZero.exp (-finite_place_order v x) := by
    rw [finite_place_order, neg_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', com_102,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ (-finite_place_order v x) : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-finite_place_order v x))) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma finite_support_finite_height_terms (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ((max 0 (-finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite := by
  have hfin : (Function.support fun w : FinitePlace F => posLog (w x)).Finite := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  have h := hfin.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  simp_rw [← log_height_eq_order]
  exact h

private lemma finite_height_sum_le_height (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      ht x := by
  rw [ht, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [log_height_eq_order]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

theorem prime_weight_le_height_div (x : F) {M : ℕ} (hM : 1 ≤ M) :
    prime_set_height {v : HeightOneSpectrum (𝓞 F) | finite_place_order v x ≤ -(M : ℤ)} ≤ ht x / M := by
  set S := {v : HeightOneSpectrum (𝓞 F) | finite_place_order v x ≤ -(M : ℤ)}
  set g : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => ((max 0 (-finite_place_order v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) with hg
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  have h_finite_119 : (Function.support g).Finite := finite_support_finite_height_terms x
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by exact_mod_cast le_max_left 0 (-finite_place_order v x)) (hN v)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, S.indicator (fun v => log (Ideal.absNorm v.asIdeal : ℝ)) v ≤
      g v * (M : ℝ)⁻¹ := by
    intro v
    by_cases wed_100 : v ∈ S
    · rw [Set.indicator_of_mem wed_100, ← div_eq_mul_inv, le_div_iff₀ h_lt_1269]
      have hv' : (M : ℤ) ≤ max 0 (-finite_place_order v x) :=
        le_max_of_le_right (by simp only [S, Set.mem_ofPred_eq] at wed_100; omega)
      have hv'' : (M : ℝ) ≤ ((max 0 (-finite_place_order v x) : ℤ) : ℝ) := by exact_mod_cast hv'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv'' (hN v)
    · rw [Set.indicator_of_notMem wed_100]
      exact mul_nonneg (hg0 v) (inv_nonneg.mpr h_lt_1269.le)
  have hsum : (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (∑ᶠ v, g v) * (M : ℝ)⁻¹ := by
    rw [finsum_mem_def, finsum_mul]
    refine finsum_le_finsum ?_ ?_ exists_ad_nilpotent_eigenvector_of_row_pairings
    · refine h_finite_119.subset fun v wed_100 => ?_
      by_contra h0
      simp only [Function.mem_support, not_not] at h0 wed_100
      have := exists_ad_nilpotent_eigenvector_of_row_pairings v
      rw [h0, zero_mul] at this
      exact wed_100 (le_antisymm this (Set.indicator_nonneg (fun _ _ => hN _) v))
    · exact (h_finite_119.subset (Function.support_mul_subset_left _ _))
  have h_loc_19600 := finite_height_sum_le_height x
  unfold prime_set_height
  rw [div_le_div_iff₀ hd h_lt_1269]
  rw [div_le_iff₀ hd] at h_loc_19600
  rw [← div_eq_mul_inv, le_div_iff₀ h_lt_1269] at hsum
  calc (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) * M ≤ ∑ᶠ v, g v := hsum
    _ ≤ ht x * finrank ℚ F := h_loc_19600

end Corollaries_1
