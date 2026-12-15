module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma curve_height_le_normalized_prime_sum (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp_1 v W ≤ 1) :
    elliptic_curve_height W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold elliptic_curve_height
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v wed_100 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_1658
    have h2 : condExp_1 v W ≠ 2 := by have := hS v h_mem_1658; omega
    simp [Function.mem_support, h2] at wed_100

private lemma log_le_of_le_pow_two {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma normalized_sum_log_norm_le (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast log_le_of_le_pow_two hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma log_discriminant_le {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := log_le_of_le_pow_two h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem dedekind_curve_auxiliary_bound : dedekind_curve_uniformity_hypothesis := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, log_height_add_le_of_finrank_le, hp, h_le_6195, h_loc_15676⟩
  subst hj
  have h := hA F W p hΔ hp h_le_6195 h_loc_15676
  have ha := (curve_height_le_normalized_prime_sum W S log_height_add_le_of_finrank_le).trans (normalized_sum_log_norm_le S hS)
  have hl := log_discriminant_le hD
  have hB : (0 : ℝ) ≤ affine_weierstrass_degree_bound A (finrank ℚ F) := Nat.cast_nonneg _
  unfold ackermann_intermediate_field_bound
  push_cast
  nlinarith

end Corollaries_1.WeierstrassArithmetic_3
