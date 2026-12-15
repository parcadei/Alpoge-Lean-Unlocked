module

public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module

private lemma one_le_integer_pair_size (x k : ℤ) : 1 ≤ integer_pair_size x k := by
  unfold integer_pair_size
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma conductor_pow_mono (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (weierstrass_conductor_1 W : ℝ) ^ a ≤ (weierstrass_conductor_1 W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_integer_pair_size W.c₄ W.Δ) hab

private lemma log_tame_conductor_nonneg {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ logTameCond_1 W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma exists_reciprocal_succ_le_1 {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem dedekind_number_field_estimate_3 : szpiro_consequences_of_parameter_bounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_reciprocal_succ_le_1 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (conductor_pow_mono W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_reciprocal_succ_le_1 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (conductor_pow_mono W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := exists_reciprocal_succ_le_1 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_reciprocal_succ_le_1 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (log_tame_conductor_nonneg W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := exists_reciprocal_succ_le_1 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (log_tame_conductor_nonneg W)) le_rfl

end Corollaries_1
