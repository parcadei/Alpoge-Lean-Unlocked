module
public import P.LogParameterIntegrality_M95130

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

private theorem abs_norm_le_norm_embedding_inv {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0 : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h_loc_10580 : (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1 : 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 wed_100
  rw [WithZeroMulInt.toNNReal_neg_apply _ h_loc_10580]
  have hk : 1 ≤ (WithZero.unzero h_loc_10580).toAdd := by
    have h1 : (1 : Multiplicative ℤ) < WithZero.unzero h_loc_10580 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa using zpow_le_zpow_right₀ hN hk

private theorem log_norm_le_pos_log_inv {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (abs_norm_le_norm_embedding_inv hy v wed_100)).trans (le_max_right _ _)

theorem number_field_structure_assertion : tuple_height_weight_le_height := by
  intro F _ _ y hy
  classical
  unfold tuple_height_weight ht
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have hg : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      log⁺ ‖FinitePlace.embedding v y⁻¹‖).Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v wed_100 h => ?_
    exact wed_100 (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with wed_100
    · exact log_norm_le_pos_log_inv hy v wed_100
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v wed_100 => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact wed_100 (by simp [finsum_eq_if, h])
  have hN : 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (log_norm_le_pos_log_inv hy v hv')).ne'

end Corollaries_1
