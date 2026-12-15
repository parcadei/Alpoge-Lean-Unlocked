import P.AevalPreservesCongruence_M69322

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem ad_cube_apply_eq_ad_apply : integer_exponent_data → lie_word_functionals → lie_word_functional_list := by
  intro m0 dot_product_singleton_words de hde
  obtain ⟨C, dot_product_singleton_words⟩ := dot_product_singleton_words de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have padic_field_derivation : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, cont_diff_at_smul_fderiv_apply⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.arithmeticAction_1^[n] v ≠ 0 := fun v wed_100 n => by
    induction n with
    | zero => exact wed_100
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ hom_100 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have constantZero_1 : 0 ≤ max C 1 * hom_100 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.arithmeticAction_1^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * hom_100 f / 2 / 2 ^ n := fun v wed_100 n => by
    have h := (dot_product_singleton_words K f _ (it v wed_100 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.arithmeticAction_1 (f.arithmeticAction_1^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n = (logHeight (f.arithmeticAction_1 (f.arithmeticAction_1^[n] v)) - de * logHeight (f.arithmeticAction_1^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos padic_field_derivation _), div_div, ← pow_succ']
    exact div_le_div₀ constantZero_1 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticAction_1^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (wed_100 f v)) :=
    fun v wed_100 => (cauchySeq_of_le_geometric_two (step v wed_100)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → wed_100 f (c • v) = wed_100 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.arithmeticAction_1^[n] (c • v) = c' • f.arithmeticAction_1^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, cont_diff_at_smul_fderiv_apply]⟩
    unfold wed_100
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := WittCoordinateLift.exists_nonzero_smul_of_common_image h0
    rw [e, scale v c hc]

end NumberFieldPolynomials_1.RationalBoxApproximation
