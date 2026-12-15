module
public import P.PrimeIndexMulPowLe_M35658
public import P.RealPolynomialCondition_M43556

@[expose] public section

namespace Corollaries_1

open Real Polynomial AbcStatement_1 NumberField

def polynomial_degree_spec_1 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ transform_lift_condition_1 : ℕ, 2 ≤ transform_lift_condition_1 → (∀ i, |f.coeff i| ≤ (transform_lift_condition_1 : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → eval_bivariate n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (transform_lift_condition_1 : ℝ) ^ A n j * |((eval_bivariate n f a b : ℤ) : ℝ)|

def indexed_degree_bound (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  indexed_field_bound M n j + M (n - 1) j

private lemma radical_nat_abs_le_abs {F : ℤ} (h : F ≠ 0) : (naturalRadical_1 F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : naturalRadical_1 F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma eval_bivariate_nat_degree (f : ℤ[X]) (a b : ℤ) :
    eval_bivariate f.natDegree f a b = differential_exactness f a b := rfl

private lemma eval_bivariate_succ_degree (f : ℤ[X]) (a b : ℤ) :
    eval_bivariate (f.natDegree + 1) f a b = b * differential_exactness f a b := by
  rw [eval_bivariate, differential_exactness, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem derived_integer_ring_bound {M : ℕ → ℕ → ℕ} (h : integer_polynomial_bound_condition M) :
    polynomial_degree_spec_1 (indexed_degree_bound M) := by
  intro n j f hsep h1 h2 transform_lift_condition_1 h_loc_6203 h_loc_16179 a b hab hF
  have h_loc_13261 : (1 : ℝ) ≤ transform_lift_condition_1 := by exact_mod_cast (by omega : 1 ≤ transform_lift_condition_1)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [eval_bivariate_nat_degree] at hF ⊢
    have hT := ring_bound_of_integer_bound h f.natDegree j f hsep rfl transform_lift_condition_1 h_loc_6203 h_loc_16179
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ h_loc_13261 (Nat.le_add_right _ _)
  · subst hn
    rw [eval_bivariate_succ_degree] at hF ⊢
    have hR := h f hsep transform_lift_condition_1 j h_loc_6203 h_loc_16179 a b hab hF
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at hR
    refine hR.trans (mul_le_mul ?_ (radical_nat_abs_le_abs hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ h_loc_13261 ?_
    simp only [indexed_degree_bound, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem computable_polynomial_estimate_1 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (indexed_degree_bound M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem polynomial_estimate_mono_1 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : indexed_degree_bound M n j ≤ indexed_degree_bound M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem integer_ring_condition_of_estimate {A : ℕ → ℕ → ℕ}
    (h : polynomial_degree_spec_1 A) : real_polynomial_condition_2 := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 transform_lift_condition_1 h_loc_6203 h_loc_16179 a b hab hF
  set H := ⌈transform_lift_condition_1⌉₊ with hH
  have h_le_3412 : transform_lift_condition_1 ≤ H := Nat.le_ceil transform_lift_condition_1
  have hle_122 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have h_le_5843 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (h_loc_16179 i).trans h_le_3412
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H hle_122 h_le_5843 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have h_le_7686 : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ transform_lift_condition_1 ^ (2 * (A n j : ℝ)) := by
    have hle_101 : (H : ℝ) ≤ transform_lift_condition_1 ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ transform_lift_condition_1)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle_101 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((eval_bivariate n f a b : ℤ) : ℝ)| := hW
    _ ≤ transform_lift_condition_1 ^ (2 * (A n j : ℝ)) * |((eval_bivariate n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end Corollaries_1
