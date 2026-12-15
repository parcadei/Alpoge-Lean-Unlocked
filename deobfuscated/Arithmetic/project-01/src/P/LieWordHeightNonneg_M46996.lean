import P.RadicalMapMaximalIdealOfReducedFibers_M20961

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

private theorem ht_nonneg_of_number_field {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem lie_word_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_1 c := by
  unfold height_1
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)]

private theorem log_discriminant_nonneg_3 (K : Type) [Field K] [NumberField K] : 0 ≤ log_discriminant K := by
  unfold log_discriminant
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem logarithmic_field_height_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ logarithmic_field_height K := by
  unfold logarithmic_field_height
  linarith [Real.log_natCast_nonneg (finrank ℚ K), log_discriminant_nonneg_3 K]

private theorem self_le_succ_pow (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem linear_factor_le_height_bound (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem multivariate_height_estimate : multivariate_height_bound := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_loc_15266 hKW hT h_le_8422 blo_104
  refine ⟨(linear_factor_le_height_bound k K s y).trans (hT.trans (h_loc_15266.trans h_le_8422)),
    hK.trans ((self_le_succ_pow K).trans (hKW.trans h_le_8422)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (lie_word_height_nonneg c) (logarithmic_field_height_nonneg F))).trans blo_104

end w_arith.FixedDegree_1
