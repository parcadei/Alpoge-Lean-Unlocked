module
public import P.KroneckerReductionHypotheses_M40439
public import P.ValuationNormOfNeZero_M43203

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem monic_integral_eval_bound (h_loc_22470 : polynomial_valuation_principle) {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (μ : ℕ) (x₀ x : Fin 2 → M)
    (Q : Polynomial (MvPolynomial (Fin 2) M)) (y : M) (hQ : Q.Monic)
    (hint : ∀ k, w'.valuation M (x₀ k) ≤ 1 ∧ w'.valuation M (x k) ≤ 1)
    (hcoeff : ∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s) ≤ 1)
    (hei_109 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * μ ≤ s 0 + s 1)
    (scaled_root_bound : (Q.map (MvPolynomial.eval x)).eval y = 0) (ϖ : M) (hϖ : ϖ ≠ 0)
    (h_loc_8553 : ∀ k, w'.valuation M ((x k - x₀ k) ^ 2) ≤ w'.valuation M ϖ) (hy : y ≠ 0) :
    (μ : ℝ) * finite_place_order w' ϖ ≤ 2 * finite_place_order w' y := by
  set f : WithZero (Multiplicative ℤ) →*₀ NNReal := WithZeroMulInt.toNNReal (e := 2) two_ne_zero
  have hf : Monotone f := (WithZeroMulInt.toNNReal_strictMono (e := 2) one_lt_two).monotone
  set v : Valuation M NNReal := (w'.valuation M).map f hf
  have wed_100 : ∀ a : M, v a = f (w'.valuation M a) := fun _ => rfl
  have h_le_3549 : ∀ a : M, w'.valuation M a ≤ 1 → v a ≤ 1 := fun a ha => by
    rw [wed_100, ← map_one f]; exact hf ha
  have h_loc_4271 := h_loc_22470 M v μ (fun _ => 1) x₀ x Q y (fun _ => one_pos) hQ
    (fun k => ⟨h_le_3549 _ (hint k).1, h_le_3549 _ (hint k).2⟩) (fun i s => h_le_3549 _ (hcoeff i s))
    (fun i s hs => by simpa using hei_109 i s hs) scaled_root_bound
  simp only [Nat.cast_one, div_one, NNReal.rpow_one] at h_loc_4271
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k - x₀ k))
  rw [← hk₀] at h_loc_4271
  have hd : v (x k₀ - x₀ k₀) ^ 2 ≤ v ϖ := by
    rw [← map_pow, wed_100, wed_100]; exact hf (h_loc_8553 k₀)
  have hsq : v y ^ 2 ≤ v ϖ ^ μ :=
    calc v y ^ 2 ≤ (v (x k₀ - x₀ k₀) ^ μ) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_4271 2
      _ = (v (x k₀ - x₀ k₀) ^ 2) ^ μ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v ϖ ^ μ := pow_le_pow_left₀ (by positivity) hd μ
  have hR : ((v y : ℝ)) ^ 2 ≤ ((v ϖ : ℝ)) ^ μ := by exact_mod_cast hsq
  rw [wed_100, wed_100, valuation_norm_of_ne_zero w' y hy, valuation_norm_of_ne_zero w' ϖ hϖ,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hR
  have int_109 : (μ : ℤ) * finite_place_order w' ϖ ≤ 2 * finite_place_order w' y := by push_cast at hR; linarith
  exact_mod_cast int_109

end Corollaries_1
