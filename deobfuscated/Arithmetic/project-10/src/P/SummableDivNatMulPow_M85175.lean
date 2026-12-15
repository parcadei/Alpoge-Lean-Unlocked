module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem has_fourier_coefficients.summable_cusp_form_coefficients {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hf : has_fourier_coefficients f a)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable fun n : ℕ => (a n : ℂ) * q ^ n := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hs := UpperHalfPlane.hasSum_qExpansion_of_norm_lt (f := f) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) hq
  simpa [hf _, smul_eq_mul] using hs.summable

theorem summable_div_nat_mul_pow {a : ℕ → ℤ} {q : ℂ} (ha : Summable fun n : ℕ => (a n : ℂ) * q ^ n) :
    Summable fun n : ℕ => (a n : ℂ) / n * q ^ n := by
  refine Summable.of_norm_bounded ha.norm fun n => ?_
  rw [div_mul_eq_mul_div, norm_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine div_le_self (norm_nonneg _) ?_
    simpa using (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)

theorem summable_fourier_subsequence {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) {q : ℂ}
    (hq : ‖q‖ < 1) : Summable fun n : ℕ => (a (h * n) : ℂ) * q ^ n := by
  set r : ℝ := ‖q‖ ^ ((h : ℝ)⁻¹)
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := Real.rpow_nonneg (norm_nonneg q) _
  have r1 : r < 1 := Real.rpow_lt_one (norm_nonneg q) hq (by positivity)
  have h_loc_1577 : r ^ h = ‖q‖ := Real.rpow_inv_natCast_pow (norm_nonneg q) hh.ne'
  have hs : Summable fun n : ℕ => ‖(a n : ℂ) * (r : ℂ) ^ n‖ :=
    summable_norm_iff.mpr (ha r (by simpa [abs_of_nonneg tendsto_inv_pow_at_top_zero] using r1))
  have hs' := hs.comp_injective (mul_right_injective₀ hh.ne')
  refine Summable.of_norm (hs'.congr fun n => ?_)
  simp [norm_pow, pow_mul, h_loc_1577, abs_of_nonneg tendsto_inv_pow_at_top_zero]

theorem integral_fourier_series_linear_combination {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (τ : ℍ) :
    integral_fourier_series (fun n => c * b n - d * e n) τ = c * integral_fourier_series b τ - d * integral_fourier_series e τ := by
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have exists_subst_hom_preserving_constant := (summable_div_nat_mul_pow (hb _ hq)).mul_left (c : ℂ)
  have matrix_transform_bound_mono_1 := (summable_div_nat_mul_pow (he _ hq)).mul_left (d : ℂ)
  simp only [integral_fourier_series, integer_q_series]
  rw [← tsum_mul_left, ← tsum_mul_left, ← exists_subst_hom_preserving_constant.tsum_sub matrix_transform_bound_mono_1]
  congr 1
  ext n
  push_cast
  ring

end Corollaries_1
