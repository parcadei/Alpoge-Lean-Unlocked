module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace com_125

open Complex LSeries

noncomputable def lseries_deriv_coeff (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem prime_tsum_eq_lseries (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (lseries_deriv_coeff g) w := by
  have h0 : lseries_deriv_coeff g 0 = 0 := by simp [lseries_deriv_coeff, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (lseries_deriv_coeff g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [lseries_deriv_coeff, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [lseries_deriv_coeff, p.2]

theorem log_mul_prime_sequence (s : ℕ → ℝ) :
    logMul (lseries_deriv_coeff fun n => (s n : ℂ)) = lseries_deriv_coeff fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, lseries_deriv_coeff]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem abscissa_deriv_coeff_le_one {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (lseries_deriv_coeff g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [lseries_deriv_coeff]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem summable_log_mul_deriv_coeff {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (lseries_deriv_coeff g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (abscissa_deriv_coeff_le_one hC).trans_lt (by exact_mod_cast hw))

theorem norm_prime_le_sum_support {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem lseries_deriv_coeff_zero_off {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : lseries_deriv_coeff g n = 0 := by
  unfold lseries_deriv_coeff
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem lseries_deriv_eq_finite_sum {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (lseries_deriv_coeff g) w = ∑ n ∈ S, lseries_deriv_coeff g n * (n : ℂ) ^ (-w) := by
  have h0 : lseries_deriv_coeff g 0 = 0 := by simp [lseries_deriv_coeff, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, lseries_deriv_coeff_zero_off hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem differentiable_lseries_finite_prime_support {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (lseries_deriv_coeff g)) := by
  have : LSeries (lseries_deriv_coeff g) = fun w => ∑ n ∈ S, lseries_deriv_coeff g n * (n : ℂ) ^ (-w) :=
    funext (lseries_deriv_eq_finite_sum hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : lseries_deriv_coeff g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [lseries_deriv_coeff, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end com_125
