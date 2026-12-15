module

public import P.ExistsDifferentiableGaloisExtension_M58285
public import P.PrimeTsumEqLseries_M42143

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence.weighted_submodule_criterion

open NumberField

theorem galois_prime_series_expansion (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes => (galois_prime_weight L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w)) := by
  have hb : ∀ n, n.Prime → ‖(fun n => (galois_prime_weight L c n : ℂ)) n‖ ≤ 1 := by
    intro n _
    have h0 := (galois_prime_weight_condition L).1 c n
    have h1 : galois_prime_weight L c n ≤ ∑ c', galois_prime_weight L c' n :=
      Finset.single_le_sum (fun c' _ => (galois_prime_weight_condition L).1 c' n) (Finset.mem_univ c)
    have h2 := (galois_prime_weight_condition L).2.1 n
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hs := summable_log_mul_deriv_coeff hb hw
  rw [log_mul_prime_sequence] at hs
  refine (hs.comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : Nat.Primes → ℕ))).congr
    fun p => ?_
  simp [Function.comp, LSeries.term_of_ne_zero p.2.ne_zero, lseries_deriv_coeff, p.2, Complex.cpow_neg,
    div_eq_mul_inv]

end com_125.InvariantPolynomialCorrespondence.weighted_submodule_criterion

namespace com_125.InvariantPolynomialCorrespondence

open NumberField

theorem exists_differentiable_prime_remainder (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shift_density_condition (galois_prime_weight L) (exceptional_primes L) δ)
    (φ : (L ≃ₐ[ℚ] L) → ℂ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes,
          ((∑ c, φ c * (galois_prime_weight L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) -
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  choose u hu using fun c => exists_differentiable_galois_extension L h c
  refine ⟨fun w => ∑ c, φ c * u c w, ?_, fun w hw => ?_⟩
  · exact DifferentiableOn.fun_sum fun c _ => (hu c).1.const_mul (φ c)
  · have e1 : ∑ c, φ c * (1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1)) =
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
      rw [← Finset.sum_mul]
      ring
    have e2 : ∑ c, φ c * ∑' p : Nat.Primes,
          (galois_prime_weight L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        ∑' p : Nat.Primes,
          ((∑ c, φ c * (galois_prime_weight L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun c _ =>
        (weighted_submodule_criterion.galois_prime_series_expansion L c hw).mul_left (φ c)]
      refine tsum_congr fun p => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    simp only [fun c => (hu c).2 w hw, mul_sub, Finset.sum_sub_distrib, e1, e2]

end com_125.InvariantPolynomialCorrespondence
