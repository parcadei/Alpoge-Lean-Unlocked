module
public import Q.ExistsBoundedCounterexampleCondition_M18194

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace PolynomialLocus

theorem weighted_total_degree_one (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((weighted_relation_iff_degree_le 0 _).1 (by simpa using (weighted_polynomial_relation_1.C (w := w) 0 (1 : k))))

theorem weighted_total_degree_pow (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, weighted_total_degree_one]
  | succ n ih => rw [pow_succ, weighted_total_degree_mul (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases szp_100 : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [weighted_total_degree_one]; omega, szp_100⟩
  push Not at szp_100
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := szp_100
  have harnack_imaginary_part : a ≠ 0 := by omega
  have h_ne_zero_842 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨h_ne_zero_368, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff harnack_imaginary_part).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', h_le_7456, hQe, hU', exists_weighted_homogeneous_monic_relation, h_mem_588⟩ := ih Q hlt h_ne_zero_368
  have h_loc_218 : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ h_ne_zero_368)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero h_le_7456, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, h_mem_588⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [weighted_total_degree_mul hF.ne_zero h_le_7456, weighted_total_degree_mul h_ne_zero_842 h_loc_218, weighted_total_degree_pow w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end PolynomialLocus

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : weighted_polynomial_relation_1 w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ weighted_polynomial_relation_1 w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, exists_weighted_homogeneous_monic_relation, h_mem_588⟩ := PolynomialLocus.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, h_mem_588⟩
  have h_loc_10578 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [weighted_relation_iff_degree_le] at hN ⊢
  rw [hPe, weighted_total_degree_mul h_loc_10578 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end MultivariatePolynomial_2
